module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkCurves.Infra.Stmts
public import DrinfeldZilberPinkCurves.Infra.RowHt
public import DrinfeldZilberPinkCurves.Infra.GammaHt
public import DrinfeldZilberPinkCurves.Infra.GammaDir
public import DrinfeldZilberPinkLowDim.Proofs.PointClosure
public import DrinfeldZilberPinkLowDim.Proofs.Sec5Dirichlet
public import DrinfeldZilberPinkLowDim.Proofs.Sec5Approx
public import DrinfeldZilberPinkLowDim.Proofs.Sec9Wiring
public import DrinfeldZilberPinkLowDim.Proofs.GaloisBase

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# `lem:gammanorm` (Section 5)

Frozen statement `ZilberPinkCurves.gammanorm`, discharged by `gammanorm_proof`.
-/

universe u v w

namespace ZilberPinkCurves.Gamma

open ZilberPinkCurves

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5 ZilberPinkLowDim.PointClosureProof Filter
open scoped Topology
open ZilberPinkCurves.RowHt

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb)

/-- There is a non-torsion point of every Drinfeld module `ψ` in `k̄`. -/
theorem exists_nontorsion (ψ : DrinfeldData Fq Kb) : ∃ z : Kb, ¬ IsTorsionPt (C := Kb) ψ z := by
  have hfin := GammaHt.finite_canHeight_le ψ (⊥ : IntermediateField (RatFunc Fq) Kb) 1
  have hinf : (Set.range fun n : ℕ => algebraMap (RatFunc Fq) Kb (RatFunc.X ^ n)).Infinite := by
    refine Set.infinite_range_of_injective fun m n h => ?_
    have h1 := (algebraMap (RatFunc Fq) Kb).injective h
    have e : ∀ k : ℕ, (RatFunc.X : RatFunc Fq) ^ k =
        algebraMap (Polynomial Fq) (RatFunc Fq) (Polynomial.X ^ k) := fun k => by simp
    have := congrArg RatFunc.intDegree h1
    rw [e, e, RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial] at this
    simpa using this
  by_contra hall
  push Not at hall
  have hsub : (Set.range fun n : ℕ => algebraMap (RatFunc Fq) Kb (RatFunc.X ^ n)) ⊆
      {z : Kb | z ∈ (⊥ : IntermediateField (RatFunc Fq) Kb) ∧
        ZilberPink.Infra.FFHeight.canHeight ψ z ≤ 1} := by
    rintro _ ⟨n, rfl⟩
    refine ⟨IntermediateField.algebraMap_mem _ _, ?_⟩
    obtain ⟨a, ha, hz⟩ := hall (algebraMap (RatFunc Fq) Kb (RatFunc.X ^ n))
    have h1 := ZilberPink.Infra.FFHeight.canHeight_phi ψ ha (algebraMap (RatFunc Fq) Kb (RatFunc.X ^ n))
    have h2 : ZilberPink.Infra.FFHeight.canHeight ψ
        (ZilberPink.Infra.FFHeight.phiEval ψ a (algebraMap (RatFunc Fq) Kb (RatFunc.X ^ n))) = 0 := by
      have : ZilberPink.Infra.FFHeight.phiEval ψ a (algebraMap (RatFunc Fq) Kb (RatFunc.X ^ n)) = 0 := hz
      rw [this]; exact ZilberPink.Infra.FFHeight.canHeight_zero ψ
    rw [h2] at h1
    have hq : (0 : ℝ) < (Fintype.card Fq : ℝ) ^ (ψ.r * a.natDegree) := by
      have : (0 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.card_pos
      positivity
    have : ZilberPink.Infra.FFHeight.canHeight ψ (algebraMap (RatFunc Fq) Kb (RatFunc.X ^ n)) = 0 := by
      rcases mul_eq_zero.mp h1.symm with h | h
      · exact absurd h hq.ne'
      · exact h
    rw [this]; exact zero_le_one
  exact hinf (hfin.subset hsub)

/-- A nonzero row supported on the `G_Q`-coordinates has non-torsion value at `γ` (`⟨γ⟩ = G_Q`). -/
theorem rowEvalB_not_torsion (qQ : Fin G.n → Bool) (γ : Fin G.n → Kb) (Cv : Set (Fin G.n → Kb))
    (hnf : IsNormalFormCurve G qQ γ Cv) (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam)
    (hend : ∀ i, (c i : Kb) ∈ endDiffs (G.cd.ψ lam)) (hQ : ∀ i, qQ i.1 = false → c i = 0)
    (hne : c ≠ 0) :
    ¬ IsTorsionPt (C := Kb) (G.cd.ψ lam) (rowEvalB G G.cd.cls (fun i => (c i : Kb)) γ) := by
  classical
  intro htors
  have hG : IsNormalized G := hnf.1
  obtain ⟨t, ht, hγ⟩ := exists_torsion_mem hG γ
  have hsub : coordQ G qQ ⊆ transl t ((Ry G Kb γ).specialSet Kb) :=
    hnf.2.2.2.2.2.2.2.2.2 _ ⟨t, Ry G Kb γ, ht, rfl⟩ (Set.singleton_subset_iff.mpr hγ)
  obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  have hjQ : qQ j.1 = true := by
    by_contra h
    exact hj (hQ j (by simpa using h))
  set b : G.Idx lam → ℕ → Kb := fun i => endoOf G lam (c i) with hb
  have hrow : IsRow G lam b := fun i => (Sec5PolarProof.endoOf_spec G lam (hend i)).1
  have hb0 : ∀ i, b i 0 = (c i : Kb) := fun i => (Sec5PolarProof.endoOf_spec G lam (hend i)).2
  -- the relation
  set ct : G.Idx lam → G.E lam := fun i => c i / ⟨G.β i.1, beta_mem_E hG i⟩ with hct
  have hbeta : ∀ i, ((ct i : G.E lam) : Kb) * G.β i.1 = (c i : Kb) := by
    intro i
    simp only [hct, IntermediateField.coe_div]
    have : G.β i.1 ≠ 0 := G.β_ne_zero i.1
    field_simp
  have hmemRy : ct ∈ (Ry G Kb γ).R lam := by
    refine Submodule.subset_span ?_
    show betaMap G lam ct ∈ torsRel G Kb lam γ
    refine ⟨b, hrow, ?_, ?_⟩
    · funext i
      show b i 0 = _
      rw [hb0 i]
      exact (hbeta i).symm
    · have := rowEvalB_rowDiff G lam b hrow γ
      have h2 : rowDiff G b = fun i => (c i : Kb) := funext hb0
      rw [h2] at this
      rw [← this]
      exact htors
  have hall : ∀ z : Kb, IsTorsionPt (C := Kb) (G.cd.ψ lam) z := by
    intro z
    set x : Fin G.n → Kb := Pi.single j.1 z with hx
    have hxQ : x ∈ coordQ G qQ := by
      intro i hi
      have : i ≠ j.1 := fun h => by rw [h] at hi; rw [hjQ] at hi; exact absurd hi (by simp)
      simp [hx, this]
    obtain ⟨h, hh, hxh⟩ := hsub hxQ
    have hvan : rowMap G b h = 0 :=
      QuotientProof.rowMap_eq_zero_of_mem G hG (Ry G Kb γ) hrow
        ⟨ct, hmemRy, fun i => by rw [hb0 i]; exact (hbeta i).symm⟩ hh
    have htor : IsTorsionPt (G.cd.ψ lam) (rowMap G b x) := by
      have hxh' : x = t + h := hxh.symm
      rw [hxh', QuotientProof.rowMap_add G hrow, hvan, add_zero]
      exact isTorsionPt_rowMap_of_isTorsion hG hrow ht
    have hxe : rowMap G b x = evalAdd (Fintype.card Fq) (b j) z := by
      unfold rowMap
      rw [Finset.sum_eq_single j]
      · simp [hx]
      · intro i _ hij
        have : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
        simp [hx, this, QuotientProof.evalAdd_zero_right]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hxe] at htor
    exact isTorsionPt_of_evalAdd (G.cd.ψ_s lam) (hrow j) (by rw [hb0 j]; exact fun h0 => hj (Subtype.ext h0)) htor
  obtain ⟨z, hz⟩ := exists_nontorsion (G.cd.ψ lam)
  exact hz (hall z)

theorem evalAdd_mem (M : IntermediateField (RatFunc Fq) Kb) {b : ℕ → Kb} (N : ℕ)
    (hN : ∀ i, N < i → b i = 0) (hb : ∀ i, b i ∈ M) {z : Kb} (hz : z ∈ M) :
    evalAdd (Fintype.card Fq) b z ∈ M := by
  unfold evalAdd
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (N + 1))]
  · refine M.sum_mem fun i _ => ?_
    simpa using mul_mem (hb i) (pow_mem hz (Fintype.card Fq ^ i))
  · intro i hi
    rw [Function.mem_support] at hi
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra h
    exact hi (by simp [hN i (by omega)])

theorem polyE_mem_intE (lam : Fin G.cd.ℓ) (a : Polynomial Fq) : polyE G lam a ∈ intE G lam := by
  show (polyToK (Fq := Fq) (Kb := Kb)).IsIntegralElem ((polyE G lam a : G.E lam) : Kb)
  rw [coe_polyE]
  exact RingHom.isIntegralElem_map (f := (polyToK (Fq := Fq) (Kb := Kb))) (x := a)

theorem mul_mem_intE (lam : Fin G.cd.ℓ) {x y : G.E lam} (hx : x ∈ intE G lam)
    (hy : y ∈ intE G lam) : x * y ∈ intE G lam := by
  have := RingHom.IsIntegralElem.mul (f := (polyToK (Fq := Fq) (Kb := Kb))) hx hy
  show (polyToK (Fq := Fq) (Kb := Kb)).IsIntegralElem ((x * y : G.E lam) : Kb)
  rw [IntermediateField.coe_mul]
  exact this

/-- The Q-integral rows with nonzero value: `c` over `B_λ`, zero on the `G_J`-coordinates, `c ≠ 0`. -/
def QIntRow (qQ : Fin G.n → Bool) (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam) : Prop :=
  (∀ i, c i ∈ intE G lam) ∧ (∀ i, qQ i.1 = false → c i = 0) ∧ c ≠ 0

theorem QIntRow.polySmul (qQ : Fin G.n → Bool) (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam)
    (hc : QIntRow G qQ lam c) (a : Polynomial Fq) (ha : a ≠ 0) :
    QIntRow G qQ lam (fun i => polyE G lam a * c i) := by
  refine ⟨fun i => mul_mem_intE G lam (polyE_mem_intE G lam a) (hc.1 i), fun i hi => ?_, ?_⟩
  · simp [hc.2.1 i hi]
  · intro h
    apply hc.2.2
    funext i
    have := congrFun h i
    have hne : polyE G lam a ≠ 0 := by
      intro h0
      have := congrArg (fun x : G.E lam => (x : Kb)) h0
      rw [coe_polyE] at this
      exact WeakZilberPink.Invariant.alpha_ne_zero ha this
    simpa [hne] using this

theorem endDiffs_of_intE (hmax : HasMaxOrders G) (lam : Fin G.cd.ℓ) {x : G.E lam}
    (hx : x ∈ intE G lam) : (x : Kb) ∈ endDiffs (G.cd.ψ lam) := hmax lam _ x.2 hx

/-- **Lower bound `λ_1`** for the heights `ĥ(f_c(γ))` of nonzero integral rows `c` on `G_Q`. -/
theorem exists_lambda1 (qQ : Fin G.n → Bool) (γ : Fin G.n → Kb) (Cv : Set (Fin G.n → Kb))
    (hnf : IsNormalFormCurve G qQ γ Cv) (lam : Fin G.cd.ℓ) :
    ∃ l : ℝ, 0 < l ∧ ∀ c : G.Idx lam → G.E lam, QIntRow G qQ lam c →
      l ≤ ZilberPink.Infra.FFHeight.canHeight (G.cd.ψ lam)
        (rowEvalB G G.cd.cls (fun i => (c i : Kb)) γ) := by
  classical
  have hG : IsNormalized G := hnf.1
  have hmax : HasMaxOrders G := hnf.2.1
  obtain ⟨K, hK, -⟩ := Sec9Wiring.exists_goodField G (∅ : Finset Kb)
  haveI : FiniteDimensional (RatFunc Fq) K := hK.1
  set L0 := IntermediateField.adjoin (RatFunc Fq) (Set.range γ) with hL0
  haveI : FiniteDimensional (RatFunc Fq) L0 :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  set K'' := K ⊔ L0 with hK''
  haveI : FiniteDimensional (RatFunc Fq) K'' := IntermediateField.finiteDimensional_sup K L0
  set T : Set Kb := {z | ∃ c : G.Idx lam → G.E lam, QIntRow G qQ lam c ∧
    z = rowEvalB G G.cd.cls (fun i => (c i : Kb)) γ} with hT
  have hTK : T ⊆ K'' := by
    rintro _ ⟨c, hc, rfl⟩
    have hend := fun i => endDiffs_of_intE G hmax lam (hc.1 i)
    rw [rowEvalB_eq_sum G lam _ hend γ]
    refine Subfield.sum_mem _ fun j _ => ?_
    obtain ⟨N, hN⟩ := (Sec5PolarProof.endoOf_spec G lam (hend j)).1.2.2.1
    refine evalAdd_mem K'' N hN (fun i => ?_) ((le_sup_right : L0 ≤ K'')
      (IntermediateField.subset_adjoin _ _ ⟨j.1, rfl⟩))
    exact (le_sup_left : K ≤ K'') (hK.2.2 lam _ (Sec5PolarProof.endoOf_spec G lam (hend j)).1 i)
  have hcl : ∀ z ∈ T, ∀ a : Polynomial Fq, a ≠ 0 →
      ZilberPink.Infra.FFHeight.phiEval (G.cd.ψ lam) a z ∈ T := by
    rintro _ ⟨c, hc, rfl⟩ a ha
    refine ⟨fun i => polyE G lam a * c i, QIntRow.polySmul G qQ lam c hc a ha, ?_⟩
    have := rowEvalB_polySmul G lam a (fun i => (c i : Kb))
      (fun i => endDiffs_of_intE G hmax lam (hc.1 i)) γ
    rw [← this]
    simp only [IntermediateField.coe_mul, coe_polyE]
  have hnt : ∀ z ∈ T, ¬ IsTorsionPt (C := Kb) (G.cd.ψ lam) z := by
    rintro _ ⟨c, hc, rfl⟩
    exact rowEvalB_not_torsion G qQ γ Cv hnf lam c (fun i => endDiffs_of_intE G hmax lam (hc.1 i))
      hc.2.1 hc.2.2
  obtain ⟨l, hl0, hl⟩ := GammaHt.exists_lower_bound (G.cd.ψ lam) K'' T hTK hcl hnt
  exact ⟨l, hl0, fun c hc => hl _ ⟨c, hc, rfl⟩⟩

/-! ## Positive definiteness -/

section PosDef

variable (qQ : Fin G.n → Bool) (lam : Fin G.cd.ℓ)

/-- The index type of the `G_Q`-coordinates of block `λ`. -/
abbrev QIdx : Type := {j : G.Idx lam // qQ j.1 = true}

/-- Extension by zero. -/
def extQ (u : QIdx G qQ lam → Einf G lam) : G.Idx lam → Einf G lam :=
  fun j => if h : qQ j.1 = true then u ⟨j, h⟩ else 0

theorem extQ_isQRow (u : QIdx G qQ lam → Einf G lam) : IsQRow G qQ (extQ G qQ lam u) := by
  intro j hj
  simp [extQ, hj]

theorem extQ_sub (u v : QIdx G qQ lam → Einf G lam) :
    extQ G qQ lam u - extQ G qQ lam v = extQ G qQ lam (u - v) := by
  funext j; by_cases h : qQ j.1 = true <;> simp [extQ, h]

theorem extQ_smul (c : Einf G lam) (u : QIdx G qQ lam → Einf G lam) :
    (fun j => c * extQ G qQ lam u j) = extQ G qQ lam (fun i => c * u i) := by
  funext j; by_cases h : qQ j.1 = true <;> simp [extQ, h]

theorem norm_extQ_le (u : QIdx G qQ lam → Einf G lam) : ‖extQ G qQ lam u‖ ≤ ‖u‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  by_cases h : qQ j.1 = true
  · simp only [extQ, h, dif_pos]; exact norm_le_pi_norm u ⟨j, h⟩
  · simp [extQ, h]

/-- The lattice `B_λ^{ι}` in `E_{λ,∞}^{ι}`. -/
def latticeQ (hz : (0 : G.E lam) ∈ intE G lam) : AddSubgroup (QIdx G qQ lam → Einf G lam) :=
  AddSubgroup.ofSub {x | ∃ c : QIdx G qQ lam → G.E lam, (∀ i, c i ∈ intE G lam) ∧
      x = fun i => coeE G (c i)} ⟨fun _ => 0, fun _ => 0, fun _ => hz, by
        funext i; exact (AbsoluteValue.Completion.coe_zero).symm⟩
    (by
      rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩
      refine ⟨fun i => c i - c' i, fun i => intE_sub G lam (hc i) (hc' i), ?_⟩
      funext i
      simp only [Pi.add_apply, Pi.neg_apply, ← sub_eq_add_neg]
      exact coeE_sub G (c i) (c' i))

theorem coeE_zero' (lam : Fin G.cd.ℓ) : coeE G (0 : G.E lam) = 0 := map_zero (coeEHom G lam)

theorem zero_mem_intE' (lam : Fin G.cd.ℓ) : (0 : G.E lam) ∈ intE G lam := by
  show (polyToK (Fq := Fq) (Kb := Kb)).IsIntegralElem ((0 : G.E lam) : Kb)
  exact ⟨Polynomial.X, Polynomial.monic_X, by simp⟩

theorem rowHtE_one (hmax : HasMaxOrders G) (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam)
    (hc : ∀ i, c i ∈ intE G lam) (y : Fin G.n → Kb) :
    rowHtE G lam c y = ZilberPink.Infra.FFHeight.canHeight (G.cd.ψ lam)
      (rowEvalB G G.cd.cls (fun i => (c i : Kb)) y) := by
  rw [rowHtE_eq G hmax lam c 1 one_ne_zero (fun i => by
    rw [map_one, one_mul]; exact endDiffs_of_intE G hmax lam (hc i)) y]
  simp [absApow, hhatBlock]

/-- **Positive definiteness** of `‖·‖_γ` on rows supported on `G_Q`. -/
theorem posdef (qQ : Fin G.n → Bool) (γ : Fin G.n → Kb) (Cv : Set (Fin G.n → Kb))
    (hnf : IsNormalFormCurve G qQ γ Cv) (lam : Fin G.cd.ℓ)
    (u : QIdx G qQ lam → Einf G lam) (hu : u ≠ 0) :
    0 < rowHtInf G lam (extQ G qQ lam u) γ := by
  classical
  have hG : IsNormalized G := hnf.1
  have hmax : HasMaxOrders G := hnf.2.1
  haveI : FiniteDimensional (RatFunc Fq) (G.E lam) :=
    endField_finiteDimensional_rel (G.cd.ψ lam) (G.cd.ψ_s lam)
  haveI := einf_properSpace G lam
  obtain ⟨l, hl0, hl⟩ := exists_lambda1 G qQ γ Cv hnf lam
  set S := hhat G γ with hS
  have hS0 : 0 ≤ S := by
    rw [hS]; unfold hhat ZilberPink.Infra.FFHeight.canHeightProd
    exact Finset.sum_nonneg fun _ _ => ZilberPink.Infra.FFHeight.canHeight_nonneg _ _
  have hr1 : 1 ≤ (G.cd.ψ lam).r := (G.cd.ψ lam).r_pos
  by_contra hneg
  have hF0 : rowHtInf G lam (extQ G qQ lam u) γ = 0 :=
    le_antisymm (not_lt.mp hneg) (rowHtInf_nonneg G hmax lam _ γ)
  set ε : ℝ := min 1 (l / (2 * (S + 1))) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  obtain ⟨ρ, hρ0, hρ⟩ := approx_core G lam
  have hcocpt : ∃ R : ℝ, ∀ x : QIdx G qQ lam → Einf G lam, ∃ g ∈ latticeQ G qQ lam (zero_mem_intE' G lam),
      ‖x - g‖ ≤ R := by
    refine ⟨ρ, fun x => ?_⟩
    choose c hc hcx using fun i => hρ (x i)
    refine ⟨fun i => coeE G (c i), ⟨c, hc, rfl⟩, ?_⟩
    exact (pi_norm_le_iff_of_nonneg hρ0.le).mpr fun i => hcx i
  obtain ⟨g, hgΓ, hg0, a, ha0, hclose⟩ := ZilberPinkCurves.GammaDir.dirichlet_poly G lam
    (latticeQ G qQ lam (zero_mem_intE' G lam)) hcocpt u hu ε hε0
  obtain ⟨c, hcint, rfl⟩ := hgΓ
  set cE : G.Idx lam → G.E lam := fun j => if h : qQ j.1 = true then c ⟨j, h⟩ else 0 with hcE
  have hcEQ : QIntRow G qQ lam cE := by
    refine ⟨fun j => ?_, fun j hj => by simp [hcE, hj], ?_⟩
    · by_cases h : qQ j.1 = true
      · simp only [hcE, h, dif_pos]; exact hcint _
      · simp only [hcE, h, dif_neg, not_false_eq_true]; exact zero_mem_intE' G lam
    · intro h0
      apply hg0
      funext i
      have := congrFun h0 i.1
      simp only [hcE, i.2, dif_pos, Pi.zero_apply] at this
      simp [this, coeE_zero']
  have hext : extQ G qQ lam (fun i => coeE G (c i)) = coeRow G lam cE := by
    funext j
    by_cases h : qQ j.1 = true
    · simp [extQ, coeRow, hcE, h]
    · simp [extQ, coeRow, hcE, h, coeE_zero']
  have hlow : l ≤ rowHtInf G lam (extQ G qQ lam (fun i => coeE G (c i))) γ := by
    rw [hext, rowHtInf_coe G hmax, rowHtE_one G hmax lam cE hcEQ.1]
    exact hl cE hcEQ
  have hlip := rowHtInf_lipschitz G hG hmax lam (extQ G qQ lam (fun i => coeE G (c i)))
    (fun j => coeE G (polyE G lam a) * extQ G qQ lam u j) γ
  rw [rowHtInf_polySmul G hmax lam _ a ha0 γ, hF0, mul_zero, sub_zero, abs_of_nonneg
    (by linarith)] at hlip
  have hnorm : ‖extQ G qQ lam (fun i => coeE G (c i)) -
      fun j => coeE G (polyE G lam a) * extQ G qQ lam u j‖ < ε := by
    rw [extQ_smul, extQ_sub]
    refine lt_of_le_of_lt (norm_extQ_le G qQ lam _) ?_
    exact hclose
  have h1 : ‖extQ G qQ lam (fun i => coeE G (c i)) -
      fun j => coeE G (polyE G lam a) * extQ G qQ lam u j‖ ^ (G.cd.ψ lam).r ≤ ε := by
    calc _ ≤ ‖extQ G qQ lam (fun i => coeE G (c i)) -
          fun j => coeE G (polyE G lam a) * extQ G qQ lam u j‖ ^ 1 :=
          pow_le_pow_of_le_one (norm_nonneg _)
            (hnorm.le.trans (min_le_left _ _)) hr1
      _ ≤ ε := by rw [pow_one]; exact hnorm.le
  have h2 : l ≤ ε * S := hlow.trans (hlip.trans (mul_le_mul_of_nonneg_right h1 hS0))
  have h3 : ε ≤ l / (2 * (S + 1)) := min_le_right _ _
  have h4 : ε * S ≤ l / (2 * (S + 1)) * S := mul_le_mul_of_nonneg_right h3 hS0
  have h5 : l / (2 * (S + 1)) * S < l := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

theorem continuous_extQ (qQ : Fin G.n → Bool) (lam : Fin G.cd.ℓ) :
    Continuous (extQ G qQ lam) := by
  refine continuous_pi fun j => ?_
  by_cases h : qQ j.1 = true
  · simp only [extQ, h, dif_pos]; exact continuous_apply _
  · simp only [extQ, h, dif_neg, not_false_eq_true]; exact continuous_const

/-- `θ^k ∈ E_{λ,∞}`. -/
def thetaPow (lam : Fin G.cd.ℓ) (k : ℕ) : Einf G lam := coeE G (polyE G lam (Polynomial.X ^ k))

theorem norm_thetaPow (lam : Fin G.cd.ℓ) (k : ℕ) :
    ‖thetaPow G lam k‖ = (Fintype.card Fq : ℝ) ^ k := by
  haveI : FiniteDimensional (RatFunc Fq) (G.E lam) :=
    endField_finiteDimensional_rel (G.cd.ψ lam) (G.cd.ψ_s lam)
  unfold thetaPow
  rw [norm_coeE, coe_polyE]
  have := absE_polyToK_mul G lam (p := (Polynomial.X ^ k : Polynomial Fq))
    (pow_ne_zero _ Polynomial.X_ne_zero) 1
  rw [Polynomial.natDegree_X_pow] at this
  simpa [absEAbv, map_one] using this

theorem thetaPow_ne_zero (lam : Fin G.cd.ℓ) (k : ℕ) : thetaPow G lam k ≠ 0 := by
  intro h
  have := norm_thetaPow G lam k
  rw [h, norm_zero] at this
  have hq : (0 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.card_pos
  exact (pow_pos hq k).ne this

theorem rowHtInf_thetaPow (qQ : Fin G.n → Bool) (hmax : HasMaxOrders G) (lam : Fin G.cd.ℓ)
    (γ : Fin G.n → Kb) (k : ℕ) (u : QIdx G qQ lam → Einf G lam) :
    rowHtInf G lam (extQ G qQ lam (thetaPow G lam k • u)) γ =
      (Fintype.card Fq : ℝ) ^ ((G.cd.ψ lam).r * k) * rowHtInf G lam (extQ G qQ lam u) γ := by
  have h := rowHtInf_polySmul G hmax lam (extQ G qQ lam u) (Polynomial.X ^ k)
    (pow_ne_zero _ Polynomial.X_ne_zero) γ
  have e : (fun j => coeE G (polyE G lam (Polynomial.X ^ k)) * extQ G qQ lam u j) =
      extQ G qQ lam (thetaPow G lam k • u) := by
    rw [extQ_smul]; rfl
  rw [e] at h
  rw [h]
  simp [absApow, Polynomial.natDegree_X_pow]

end PosDef

section Bound

variable (qQ : Fin G.n → Bool)

/-- **Lower bound on `E_{λ,∞}^{ι}`**: `C ‖u‖^r ≤ ‖u‖_γ^r`. -/
theorem lower_Q (γ : Fin G.n → Kb) (Cv : Set (Fin G.n → Kb))
    (hnf : IsNormalFormCurve G qQ γ Cv) (lam : Fin G.cd.ℓ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : QIdx G qQ lam → Einf G lam,
      C * ‖u‖ ^ (G.cd.ψ lam).r ≤ rowHtInf G lam (extQ G qQ lam u) γ := by
  classical
  have hmax : HasMaxOrders G := hnf.2.1
  haveI : FiniteDimensional (RatFunc Fq) (G.E lam) :=
    endField_finiteDimensional_rel (G.cd.ψ lam) (G.cd.ψ_s lam)
  haveI := einf_properSpace G lam
  set q : ℝ := (Fintype.card Fq : ℝ) with hqdef
  have hq : 1 < q := by
    rw [hqdef]; exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card Fq)
  have hq0 : 0 < q := by linarith
  set r := (G.cd.ψ lam).r with hr
  set F : (QIdx G qQ lam → Einf G lam) → ℝ := fun u => rowHtInf G lam (extQ G qQ lam u) γ with hF
  have hFc : Continuous F :=
    (continuous_rowHtInf G hmax lam γ).comp (continuous_extQ G qQ lam)
  -- the compact annulus
  set A : Set (QIdx G qQ lam → Einf G lam) := {u | 1 ≤ ‖u‖ ∧ ‖u‖ ≤ q} with hA
  have hAc : IsCompact A := by
    refine (isCompact_closedBall (0 : QIdx G qQ lam → Einf G lam) q).of_isClosed_subset ?_ ?_
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · intro u hu; simpa using hu.2
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ u ∈ A, m ≤ F u := by
    rcases A.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨u0, hu0, hmin⟩ := hAc.exists_isMinOn h hFc.continuousOn
      refine ⟨F u0, posdef G qQ γ Cv hnf lam u0 ?_, fun u hu => hmin hu⟩
      intro h0; have := hu0.1; rw [h0, norm_zero] at this; linarith
  have hqr : 0 < q ^ r := pow_pos hq0 r
  refine ⟨m / q ^ r, by positivity, fun u => ?_⟩
  by_cases hu : u = 0
  · subst hu
    rw [norm_zero, zero_pow (G.cd.ψ lam).r_pos.ne', mul_zero]
    exact rowHtInf_nonneg G hmax lam _ γ
  have hs : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hscale : ∀ (k : ℕ) (v : QIdx G qQ lam → Einf G lam), ‖thetaPow G lam k • v‖ = q ^ k * ‖v‖ := by
    intro k v; rw [norm_smul, norm_thetaPow]
  rcases le_or_gt 1 ‖u‖ with h1 | h1
  · -- scale down
    obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near h1 hq
    set v : QIdx G qQ lam → Einf G lam := (thetaPow G lam k)⁻¹ • u with hv
    have huv : u = thetaPow G lam k • v := by
      rw [hv, smul_smul, mul_inv_cancel₀ (thetaPow_ne_zero G lam k), one_smul]
    have hqk : 0 < q ^ k := pow_pos hq0 k
    have hnv : ‖v‖ = ‖u‖ / q ^ k := by
      rw [eq_div_iff hqk.ne', mul_comm, ← hscale, ← huv]
    have hvA : v ∈ A := by
      refine ⟨?_, ?_⟩
      · rw [hnv, le_div_iff₀ hqk]; simpa using hk1
      · rw [hnv, div_le_iff₀ hqk]; calc ‖u‖ ≤ q ^ (k + 1) := hk2.le
          _ = q * q ^ k := by ring
    have h2 := rowHtInf_thetaPow G qQ hmax lam γ k v
    rw [← huv] at h2
    have hFu : F u = q ^ (r * k) * F v := h2
    have hmv := hm v hvA
    have hnu : ‖u‖ = q ^ k * ‖v‖ := by rw [← hscale, ← huv]
    calc m / q ^ r * ‖u‖ ^ r = m * (q ^ k) ^ r * (‖v‖ ^ r / q ^ r) := by
          rw [hnu, mul_pow]; field_simp
      _ ≤ m * (q ^ k) ^ r * 1 := by
          gcongr
          rw [div_le_one hqr]
          exact pow_le_pow_left₀ (norm_nonneg _) (hvA.2) r
      _ = q ^ (r * k) * m := by rw [mul_one, ← pow_mul, mul_comm k r]; ring
      _ ≤ F u := by rw [hFu]; exact mul_le_mul_of_nonneg_left hmv (pow_nonneg hq0.le _)
  · -- scale up
    have h1' : 1 ≤ 1 / ‖u‖ := by rw [le_div_iff₀ hs]; linarith
    obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near h1' hq
    set w : QIdx G qQ lam → Einf G lam := thetaPow G lam (k + 1) • u with hw
    have hqk : 0 < q ^ (k + 1) := pow_pos hq0 _
    have hnw : ‖w‖ = q ^ (k + 1) * ‖u‖ := hscale _ _
    have hwA : w ∈ A := by
      refine ⟨?_, ?_⟩
      · rw [hnw]
        have : 1 < q ^ (k + 1) * ‖u‖ := by
          rw [div_lt_iff₀ hs] at hk2; linarith
        exact this.le
      · rw [hnw]
        have : q ^ k * ‖u‖ ≤ 1 := by
          rw [le_div_iff₀ hs] at hk1; exact hk1
        calc q ^ (k + 1) * ‖u‖ = q * (q ^ k * ‖u‖) := by ring
          _ ≤ q * 1 := by gcongr
          _ = q := mul_one q
    have hFw : F w = q ^ (r * (k + 1)) * F u := rowHtInf_thetaPow G qQ hmax lam γ (k + 1) u
    have hmw := hm w hwA
    have hpos : 0 < q ^ (r * (k + 1)) := pow_pos hq0 _
    have hnu : ‖u‖ ^ r * (q ^ (k + 1)) ^ r = ‖w‖ ^ r := by rw [hnw, mul_pow]; ring
    have hwr : ‖w‖ ^ r ≤ q ^ r := pow_le_pow_left₀ (norm_nonneg _) hwA.2 r
    have hqq : (q ^ (k + 1)) ^ r = q ^ (r * (k + 1)) := by rw [← pow_mul]; ring_nf
    have : m ≤ q ^ (r * (k + 1)) * F u := hFw ▸ hmw
    rw [div_mul_eq_mul_div, div_le_iff₀ hqr]
    calc m * ‖u‖ ^ r ≤ q ^ (r * (k + 1)) * F u * ‖u‖ ^ r := by gcongr
      _ = F u * (‖u‖ ^ r * (q ^ (k + 1)) ^ r) := by rw [hqq]; ring
      _ = F u * ‖w‖ ^ r := by rw [hnu]
      _ ≤ F u * q ^ r := by
          gcongr
          exact (rowHtInf_nonneg G hmax lam _ γ)
      _ = F u * q ^ r := rfl

end Bound

theorem exists_pos_le_fin {ι : Type} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ f i := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i0, hi0⟩ := Finite.exists_min f
    exact ⟨f i0, hf i0, hi0⟩

theorem rowNorm_le_norm_restr (qQ : Fin G.n → Bool) (lam : Fin G.cd.ℓ) (b : G.Idx lam → Einf G lam)
    (hb : IsQRow G qQ b) :
    rowNorm G b ≤ ‖fun j : QIdx G qQ lam => b j.1‖ := by
  unfold rowNorm
  refine Real.iSup_le (fun j => ?_) (norm_nonneg _)
  by_cases h : qQ j.1 = true
  · exact norm_le_pi_norm (fun j : QIdx G qQ lam => b j.1) ⟨j, h⟩
  · have : b j = 0 := hb j (by simpa using h)
    rw [this, norm_zero]; exact norm_nonneg _

theorem extQ_restr (qQ : Fin G.n → Bool) (lam : Fin G.cd.ℓ) (b : G.Idx lam → Einf G lam)
    (hb : IsQRow G qQ b) : extQ G qQ lam (fun j : QIdx G qQ lam => b j.1) = b := by
  funext j
  by_cases h : qQ j.1 = true
  · simp [extQ, h]
  · simp [extQ, h, hb j (by simpa using h)]

/-- **`lem:gammanorm`** (frozen statement `gammanorm`). -/
theorem gammanorm_core (qQ : Fin G.n → Bool) (γ : Fin G.n → Kb) (Cv : Set (Fin G.n → Kb))
    (hnf : IsNormalFormCurve G qQ γ Cv) :
    ∃ c : ℝ, 0 < c ∧ ∀ (lam : Fin G.cd.ℓ) (b : G.Idx lam → Einf G lam), IsQRow G qQ b →
      (c * rowNorm G b) ^ (G.cd.ψ lam).r ≤ rowHtInf G lam b γ := by
  choose C hC0 hC using fun lam => lower_Q G qQ γ Cv hnf lam
  set c₀ : Fin G.cd.ℓ → ℝ := fun lam => C lam ^ ((1 : ℝ) / (G.cd.ψ lam).r) with hc₀
  have hc₀pos : ∀ lam, 0 < c₀ lam := fun lam => Real.rpow_pos_of_pos (hC0 lam) _
  obtain ⟨c, hc0, hc⟩ := exists_pos_le_fin c₀ hc₀pos
  refine ⟨c, hc0, fun lam b hb => ?_⟩
  have h1 := hC lam (fun j : QIdx G qQ lam => b j.1)
  rw [extQ_restr G qQ lam b hb] at h1
  have hr : (0 : ℝ) < (G.cd.ψ lam).r := by exact_mod_cast (G.cd.ψ lam).r_pos
  have h2 : (c₀ lam) ^ (G.cd.ψ lam).r = C lam := by
    rw [hc₀]; simp only
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hC0 lam).le, one_div, inv_mul_cancel₀ hr.ne',
      Real.rpow_one]
  refine le_trans ?_ h1
  rw [mul_pow]
  calc c ^ (G.cd.ψ lam).r * rowNorm G b ^ (G.cd.ψ lam).r
      ≤ (c₀ lam) ^ (G.cd.ψ lam).r * ‖fun j : QIdx G qQ lam => b j.1‖ ^ (G.cd.ψ lam).r := by
        have hrn : 0 ≤ rowNorm G b := Real.iSup_nonneg fun _ => norm_nonneg _
        exact mul_le_mul (pow_le_pow_left₀ hc0.le (hc lam) _)
          (pow_le_pow_left₀ hrn (rowNorm_le_norm_restr G qQ lam b hb) _)
          (pow_nonneg hrn _) (pow_nonneg (hc₀pos lam).le _)
    _ = _ := by rw [h2]

/-- **`lem:gammanorm`.** -/
theorem gammanorm_proof (Fq : Type w) [Field Fq] [Fintype Fq] (Kb : Type v) [Field Kb]
    [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] :
    GammanormStmt Fq Kb := by
  intro G hP hT qQ γ Cv hnf
  exact gammanorm_core G qQ γ Cv hnf

end

end ZilberPinkCurves.Gamma
