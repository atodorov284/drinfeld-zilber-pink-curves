module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkLowDim.Proofs.Sec5PosCurves

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Reduced bases of `B_λ`-lattices in `E_{λ,∞}^ι` (`lem:reduced`)

For a `B_λ`-stable, discrete, cocompact subgroup `P` of `E_{λ,∞}^ι` (sup norm) there are a basis
`w_l ∈ P` with `a₀ P ⊆ ∑ B w_l` and `|c_l| ‖w_l‖ ≤ C ‖∑ c_l w_l‖`, with `C`, `a₀` depending only on
`λ` and `#ι`. Induction on `#ι` with a minimal vector, following the manuscript; only the triangle
inequality is used (no ultrametric estimates), which changes the constants.

The uniform constants come from one pigeonhole lemma (`exists_pigeon`): `closedBall 0 ρ` is covered by
`K` balls of radius `1/4`, so for every `z` two of `z, θz, …, θ^K z` agree modulo `B` up to `< 1/2`.
-/

universe v w

namespace ZilberPinkCurves.ReducedLattice

open DenisAxSchanuel WeakZilberPink ZilberPinkLowDim ZilberPinkLowDim.Sec5

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb) (lam : Fin G.cd.ℓ)

/-! ## Basic facts on `A`, `B` inside `E_{λ,∞}` -/

/-- `A → E_{λ,∞}` as a ring homomorphism. -/
def polyHom : Polynomial Fq →+* Einf G lam :=
  (Sec5.coeEHom G lam).comp
    ((algebraMap (RatFunc Fq) (G.E lam)).comp (algebraMap (Polynomial Fq) (RatFunc Fq)))

theorem polyEinf_eq (a : Polynomial Fq) : polyEinf G lam a = polyHom G lam a := rfl

theorem polyEinf_eq_coeE (a : Polynomial Fq) :
    polyEinf G lam a = coeE G (Sec5PosCurves.polyE G lam a) := rfl

theorem norm_polyEinf (a : Polynomial Fq) (ha : a ≠ 0) :
    ‖polyEinf G lam a‖ = (Fintype.card Fq : ℝ) ^ a.natDegree :=
  Sec5PosCurves.norm_coeE_polyE G lam a ha

theorem polyEinf_ne_zero {a : Polynomial Fq} (ha : a ≠ 0) : polyEinf G lam a ≠ 0 := by
  intro h
  have := norm_polyEinf G lam a ha
  rw [h, norm_zero] at this
  have hq : (0 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.card_pos
  exact (pow_pos hq _).ne this

theorem polyE_mem_intE (a : Polynomial Fq) : Sec5PosCurves.polyE G lam a ∈ intE G lam := by
  show (polyToK (Fq := Fq) (Kb := Kb)).IsIntegralElem
    ((Sec5PosCurves.polyE G lam a : G.E lam) : Kb)
  exact RingHom.isIntegralElem_map (f := (polyToK (Fq := Fq) (Kb := Kb))) (x := a)

theorem mul_mem_intE {x y : G.E lam} (hx : x ∈ intE G lam) (hy : y ∈ intE G lam) :
    x * y ∈ intE G lam := by
  have := RingHom.IsIntegralElem.mul (f := (polyToK (Fq := Fq) (Kb := Kb))) hx hy
  show (polyToK (Fq := Fq) (Kb := Kb)).IsIntegralElem ((x * y : G.E lam) : Kb)
  rw [IntermediateField.coe_mul]
  exact this

theorem add_mem_intE {x y : G.E lam} (hx : x ∈ intE G lam) (hy : y ∈ intE G lam) :
    x + y ∈ intE G lam := by
  have := RingHom.IsIntegralElem.add (f := (polyToK (Fq := Fq) (Kb := Kb))) hx hy
  show (polyToK (Fq := Fq) (Kb := Kb)).IsIntegralElem ((x + y : G.E lam) : Kb)
  rw [IntermediateField.coe_add]
  exact this

theorem neg_mem_intE {x : G.E lam} (hx : x ∈ intE G lam) : -x ∈ intE G lam := by
  have := RingHom.IsIntegralElem.neg (f := (polyToK (Fq := Fq) (Kb := Kb))) hx
  show (polyToK (Fq := Fq) (Kb := Kb)).IsIntegralElem ((-x : G.E lam) : Kb)
  rw [IntermediateField.coe_neg]
  exact this

theorem sub_mem_intE {x y : G.E lam} (hx : x ∈ intE G lam) (hy : y ∈ intE G lam) :
    x - y ∈ intE G lam := by
  rw [sub_eq_add_neg]; exact add_mem_intE G lam hx (neg_mem_intE G lam hy)

theorem zero_mem_intE : (0 : G.E lam) ∈ intE G lam := by
  show (polyToK (Fq := Fq) (Kb := Kb)).IsIntegralElem ((0 : G.E lam) : Kb)
  exact ⟨Polynomial.X, Polynomial.monic_X, by simp⟩

theorem coeE_add (x y : G.E lam) : coeE G (x + y) = coeE G x + coeE G y :=
  map_add (Sec5.coeEHom G lam) x y

theorem coeE_sub (x y : G.E lam) : coeE G (x - y) = coeE G x - coeE G y :=
  map_sub (Sec5.coeEHom G lam) x y

theorem coeE_mul (x y : G.E lam) : coeE G (x * y) = coeE G x * coeE G y :=
  map_mul (Sec5.coeEHom G lam) x y

theorem coeE_zero : coeE G (0 : G.E lam) = 0 := map_zero (Sec5.coeEHom G lam)

/-! ## The pigeonhole lemma -/

theorem X_pow_sub_X_pow_ne_zero {i i' : ℕ} (h : i < i') :
    (Polynomial.X ^ i' - Polynomial.X ^ i : Polynomial Fq) ≠ 0 := by
  intro h0
  have := congrArg (fun p : Polynomial Fq => p.coeff i') h0
  simp [Polynomial.coeff_X_pow, h.ne'] at this

/-- **Pigeonhole.** There is `K` such that for every `z ∈ E_{λ,∞}` there are `i < i' ≤ K` and `β ∈ B`
with `|(θ^{i'} - θ^i) z - β| < 1/2`. -/
theorem exists_pigeon : ∃ K : ℕ, ∀ z : Einf G lam, ∃ i i' : ℕ, i < i' ∧ i' ≤ K ∧
    ∃ β ∈ intE G lam,
      ‖polyEinf G lam (Polynomial.X ^ i' - Polynomial.X ^ i) * z - coeE G β‖ < 1 / 2 := by
  classical
  have : FiniteDimensional (RatFunc Fq) (G.E lam) :=
    endField_finiteDimensional_rel (G.cd.ψ lam) (G.cd.ψ_s lam)
  have := einf_properSpace G lam
  obtain ⟨ρ, hρ0, hρ⟩ := approx_core G lam
  have hcpt : IsCompact (Metric.closedBall (0 : Einf G lam) ρ) := isCompact_closedBall _ _
  obtain ⟨X, hXf, hcov⟩ := Metric.totallyBounded_iff.mp hcpt.totallyBounded (1 / 4)
    (by norm_num)
  refine ⟨hXf.toFinset.card, fun z => ?_⟩
  have hrep : ∀ i : ℕ, ∃ β ∈ intE G lam, ∃ x ∈ hXf.toFinset,
      polyEinf G lam (Polynomial.X ^ i) * z - coeE G β ∈ Metric.ball x (1 / 4) := by
    intro i
    obtain ⟨β, hβ, hd⟩ := hρ (polyEinf G lam (Polynomial.X ^ i) * z)
    have hmem : polyEinf G lam (Polynomial.X ^ i) * z - coeE G β ∈
        Metric.closedBall (0 : Einf G lam) ρ := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hd
    obtain ⟨x, hx, hxm⟩ := Set.mem_iUnion₂.mp (hcov hmem)
    exact ⟨β, hβ, x, hXf.mem_toFinset.mpr hx, hxm⟩
  choose β hβ x hx hxm using hrep
  obtain ⟨i, hi, i', hi', hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (hXf.toFinset.card + 1)) (t := hXf.toFinset) (f := x)
    (by simp) (fun i _ => hx i)
  have key : ∀ j j' : ℕ, x j = x j' →
      ‖polyEinf G lam (Polynomial.X ^ j' - Polynomial.X ^ j) * z - coeE G (β j' - β j)‖ < 1 / 2 := by
    intro j j' hjj
    have h1 := hxm j
    have h2 := hxm j'
    rw [hjj] at h1
    rw [Metric.mem_ball] at h1 h2
    have e : polyEinf G lam (Polynomial.X ^ j' - Polynomial.X ^ j) * z - coeE G (β j' - β j) =
        (polyEinf G lam (Polynomial.X ^ j') * z - coeE G (β j')) -
          (polyEinf G lam (Polynomial.X ^ j) * z - coeE G (β j)) := by
      rw [polyEinf_eq, polyEinf_eq, polyEinf_eq, map_sub, coeE_sub]; ring
    rw [e, ← dist_eq_norm]
    calc _ ≤ dist (polyEinf G lam (Polynomial.X ^ j') * z - coeE G (β j')) (x j') +
          dist (x j') (polyEinf G lam (Polynomial.X ^ j) * z - coeE G (β j)) := dist_triangle _ _ _
      _ < 1 / 4 + 1 / 4 := by rw [dist_comm (x j')]; exact add_lt_add h2 h1
      _ = 1 / 2 := by norm_num
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨i, i', h, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi'), β i' - β i,
      sub_mem_intE G lam (hβ i') (hβ i), key i i' heq⟩
  · exact ⟨i', i, h, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi), β i - β i',
      sub_mem_intE G lam (hβ i) (hβ i'), key i' i heq.symm⟩

/-! ## Lattices -/

section Lattice

variable {ι : Type} [Fintype ι]

/-- `P` is a `B`-lattice: `B`-stable, discrete and cocompact. -/
def IsLat (P : AddSubgroup (ι → Einf G lam)) : Prop :=
  (∀ c ∈ intE G lam, ∀ v ∈ P, coeE G c • v ∈ P) ∧
  (∃ r : ℝ, 0 < r ∧ ∀ v ∈ P, v ≠ 0 → r ≤ ‖v‖) ∧
  (∃ R : ℝ, ∀ y : ι → Einf G lam, ∃ v ∈ P, ‖y - v‖ ≤ R)

/-- The conclusion of `lem:reduced` for `P` with constants `a₀`, `C`. -/
def Concl (a₀ : Polynomial Fq) (C : ℝ) (P : AddSubgroup (ι → Einf G lam)) : Prop :=
  ∃ wv : ι → (ι → Einf G lam), (∀ l, wv l ∈ P) ∧ LinearIndependent (Einf G lam) wv ∧
    (∀ v ∈ P, ∃ b : ι → G.E lam, (∀ l, b l ∈ intE G lam) ∧
      polyEinf G lam a₀ • v = ∑ l, coeE G (b l) • wv l) ∧
    ∀ c : ι → Einf G lam, ∀ l, ‖c l‖ * ‖wv l‖ ≤ C * ‖∑ l, c l • wv l‖

/-- A discrete subgroup meets every closed ball in a finite set. -/
theorem finite_ball (P : AddSubgroup (ι → Einf G lam)) {r : ℝ} (hr : 0 < r)
    (hP : ∀ v ∈ P, v ≠ 0 → r ≤ ‖v‖) (R : ℝ) : {v | v ∈ P ∧ ‖v‖ ≤ R}.Finite := by
  classical
  have : FiniteDimensional (RatFunc Fq) (G.E lam) :=
    endField_finiteDimensional_rel (G.cd.ψ lam) (G.cd.ψ_s lam)
  have := einf_properSpace G lam
  have hcpt : IsCompact (Metric.closedBall (0 : ι → Einf G lam) R) := isCompact_closedBall _ _
  obtain ⟨X, hXf, hcov⟩ := Metric.totallyBounded_iff.mp hcpt.totallyBounded (r / 2)
    (half_pos hr)
  have hc : ∀ v : ι → Einf G lam, v ∈ {v | v ∈ P ∧ ‖v‖ ≤ R} →
      ∃ x ∈ X, v ∈ Metric.ball x (r / 2) := fun v hv => by
    have hmem : v ∈ Metric.closedBall (0 : ι → Einf G lam) R := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hv.2
    obtain ⟨x, hx, hxm⟩ := Set.mem_iUnion₂.mp (hcov hmem)
    exact ⟨x, hx, hxm⟩
  let f : (ι → Einf G lam) → (ι → Einf G lam) := fun v =>
    if h : v ∈ {v | v ∈ P ∧ ‖v‖ ≤ R} then (hc v h).choose else 0
  refine Set.Finite.of_finite_image (f := f) (hXf.subset ?_) ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [f, dif_pos hv]
    exact (hc v hv).choose_spec.1
  · intro v hv v' hv' hff
    simp only [f, dif_pos hv, dif_pos hv'] at hff
    have h1 := (hc v hv).choose_spec.2
    have h2 := (hc v' hv').choose_spec.2
    rw [hff] at h1
    rw [Metric.mem_ball] at h1 h2
    by_contra hne
    have hsub : v - v' ∈ P := P.sub_mem hv.1 hv'.1
    have := hP _ hsub (sub_ne_zero.mpr hne)
    have hd : ‖v - v'‖ < r := by
      rw [← dist_eq_norm]
      calc dist v v' ≤ dist v (hc v' hv').choose + dist (hc v' hv').choose v' :=
            dist_triangle _ _ _
        _ < r / 2 + r / 2 := by rw [dist_comm _ v']; exact add_lt_add h1 h2
        _ = r := by ring
    linarith

/-- An element of `E_{λ,∞}` of norm `> R`. -/
theorem exists_large (R : ℝ) : ∃ c : Einf G lam, R < ‖c‖ := by
  have hq : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt R hq
  refine ⟨polyEinf G lam (Polynomial.X ^ k), ?_⟩
  rw [norm_polyEinf G lam _ (pow_ne_zero _ Polynomial.X_ne_zero), Polynomial.natDegree_X_pow]
  exact hk

/-- A minimal nonzero vector. -/
theorem exists_min_vec [Nonempty ι] (P : AddSubgroup (ι → Einf G lam)) (hP : IsLat G lam P) :
    ∃ w₁ ∈ P, w₁ ≠ 0 ∧ ∀ v ∈ P, v ≠ 0 → ‖w₁‖ ≤ ‖v‖ := by
  classical
  obtain ⟨-, ⟨r, hr, hdisc⟩, ⟨R, hR⟩⟩ := hP
  obtain ⟨c, hc⟩ := exists_large G lam R
  obtain ⟨v₀, hv₀, hd⟩ := hR (fun _ => c)
  have hv₀0 : v₀ ≠ 0 := by
    rintro rfl
    rw [sub_zero] at hd
    have := norm_le_pi_norm (fun _ : ι => c) (Classical.arbitrary ι)
    linarith
  set S := {v | v ∈ P ∧ ‖v‖ ≤ ‖v₀‖}
  have hSf : (S ∩ {v | v ≠ 0}).Finite :=
    (finite_ball G lam P hr hdisc ‖v₀‖).subset Set.inter_subset_left
  obtain ⟨w₁, ⟨⟨hw₁P, hw₁le⟩, hw₁0⟩, hmin⟩ :=
    Set.exists_min_image (S ∩ {v | v ≠ 0}) (fun v => ‖v‖) hSf ⟨v₀, ⟨hv₀, le_rfl⟩, hv₀0⟩
  refine ⟨w₁, hw₁P, hw₁0, fun v hv hv0 => ?_⟩
  by_cases h : ‖v‖ ≤ ‖v₀‖
  · exact hmin v ⟨⟨hv, h⟩, hv0⟩
  · exact hw₁le.trans (le_of_not_ge h)

/-- A coordinate realizing the sup norm. -/
theorem exists_max_coord (w₁ : ι → Einf G lam) (hw : w₁ ≠ 0) : ∃ j, ‖w₁‖ ≤ ‖w₁ j‖ := by
  by_contra h
  push Not at h
  have hpos : 0 < ‖w₁‖ := norm_pos_iff.mpr hw
  exact lt_irrefl _ ((pi_norm_lt_iff hpos).mpr h)

end Lattice

/-! ## Projection along a vector -/

section Proj

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `x ↦ (x_k - (x_j / w_j) w_k)_{k ≠ j}`. -/
def proj (w₁ : ι → Einf G lam) (j : ι) :
    (ι → Einf G lam) →ₗ[Einf G lam] ({k // k ≠ j} → Einf G lam) where
  toFun x k := x k - (x j / w₁ j) * w₁ k
  map_add' x y := by funext k; simp only [Pi.add_apply]; ring
  map_smul' c x := by funext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Extension by `0` at `j`. -/
def extz (j : ι) (y : {k // k ≠ j} → Einf G lam) : ι → Einf G lam :=
  fun k => if h : k = j then 0 else y ⟨k, h⟩

variable {G lam}

theorem proj_apply (w₁ : ι → Einf G lam) (j : ι) (x : ι → Einf G lam) (k : {k // k ≠ j}) :
    proj G lam w₁ j x k = x k - (x j / w₁ j) * w₁ k := rfl

theorem proj_self (w₁ : ι → Einf G lam) (j : ι) (hj : w₁ j ≠ 0) : proj G lam w₁ j w₁ = 0 := by
  funext k; rw [proj_apply, div_self hj, one_mul, sub_self]; rfl

theorem proj_extz (w₁ : ι → Einf G lam) (j : ι) (y : {k // k ≠ j} → Einf G lam) :
    proj G lam w₁ j (extz G lam j y) = y := by
  funext k
  rw [proj_apply]
  simp [extz, k.2]

theorem decomp (w₁ : ι → Einf G lam) (j : ι) (hj : w₁ j ≠ 0) (x : ι → Einf G lam) :
    x = extz G lam j (proj G lam w₁ j x) + (x j / w₁ j) • w₁ := by
  funext k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, extz]
  by_cases h : k = j
  · subst h; simp [div_mul_cancel₀ _ hj]
  · simp only [h, dif_neg, not_false_eq_true, proj_apply]; ring

theorem norm_extz_le (j : ι) (y : {k // k ≠ j} → Einf G lam) : ‖extz G lam j y‖ ≤ ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k => ?_
  simp only [extz]
  split_ifs with h
  · simp
  · exact norm_le_pi_norm y _

theorem norm_proj_le (w₁ : ι → Einf G lam) (j : ι) (hj : ∀ k, ‖w₁ k‖ ≤ ‖w₁ j‖)
    (x : ι → Einf G lam) : ‖proj G lam w₁ j x‖ ≤ 2 * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
  rw [proj_apply]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖x k‖ ≤ ‖x‖ := norm_le_pi_norm x _
  have h2 : ‖x j / w₁ j * w₁ k‖ ≤ ‖x‖ := by
    rw [norm_mul, norm_div]
    by_cases h0 : ‖w₁ j‖ = 0
    · rw [h0, div_zero, zero_mul]; exact norm_nonneg _
    · calc ‖x j‖ / ‖w₁ j‖ * ‖w₁ k‖ ≤ ‖x j‖ / ‖w₁ j‖ * ‖w₁ j‖ :=
            mul_le_mul_of_nonneg_left (hj k) (by positivity)
        _ = ‖x j‖ := div_mul_cancel₀ _ h0
        _ ≤ ‖x‖ := norm_le_pi_norm x _
  linarith

end Proj

/-! ## Uniform constants -/

/-- The pigeonhole lemma with a bound `M` on `|θ^{i'} - θ^i|`. -/
theorem pigeon_norm : ∃ (K : ℕ) (M : ℝ), 0 < M ∧ ∀ z : Einf G lam, ∃ i i' : ℕ, i < i' ∧ i' ≤ K ∧
    ‖polyEinf G lam (Polynomial.X ^ i' - Polynomial.X ^ i)‖ ≤ M ∧ ∃ β ∈ intE G lam,
      ‖polyEinf G lam (Polynomial.X ^ i' - Polynomial.X ^ i) * z - coeE G β‖ < 1 / 2 := by
  obtain ⟨K, hK⟩ := exists_pigeon G lam
  have hq : (1 : ℝ) ≤ Fintype.card Fq := by exact_mod_cast Fintype.card_pos
  refine ⟨K, 2 * (Fintype.card Fq : ℝ) ^ K, by positivity, fun z => ?_⟩
  obtain ⟨i, i', hii, hi'K, β, hβ, hlt⟩ := hK z
  refine ⟨i, i', hii, hi'K, ?_, β, hβ, hlt⟩
  rw [polyEinf_eq, map_sub, ← polyEinf_eq, ← polyEinf_eq]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_polyEinf G lam _ (pow_ne_zero _ Polynomial.X_ne_zero),
    norm_polyEinf G lam _ (pow_ne_zero _ Polynomial.X_ne_zero), Polynomial.natDegree_X_pow,
    Polynomial.natDegree_X_pow]
  have h1 : (Fintype.card Fq : ℝ) ^ i' ≤ (Fintype.card Fq : ℝ) ^ K := pow_le_pow_right₀ hq hi'K
  have h2 : (Fintype.card Fq : ℝ) ^ i ≤ (Fintype.card Fq : ℝ) ^ K :=
    pow_le_pow_right₀ hq (hii.le.trans hi'K)
  linarith

/-- The uniform denominator `a_B = ∏_{i < i' ≤ K} (θ^{i'} - θ^i)`. -/
def aB (K : ℕ) : Polynomial Fq :=
  ∏ i' ∈ Finset.range (K + 1), ∏ i ∈ Finset.range i', (Polynomial.X ^ i' - Polynomial.X ^ i)

theorem aB_ne_zero (K : ℕ) : aB (Fq := Fq) K ≠ 0 := by
  unfold aB
  refine Finset.prod_ne_zero_iff.mpr fun i' _ => Finset.prod_ne_zero_iff.mpr fun i hi => ?_
  exact X_pow_sub_X_pow_ne_zero (Finset.mem_range.mp hi)

theorem dvd_aB {K i i' : ℕ} (hii : i < i') (hi'K : i' ≤ K) :
    (Polynomial.X ^ i' - Polynomial.X ^ i : Polynomial Fq) ∣ aB K := by
  unfold aB
  have h1 : (Polynomial.X ^ i' - Polynomial.X ^ i : Polynomial Fq) ∣
      ∏ k ∈ Finset.range i', (Polynomial.X ^ i' - Polynomial.X ^ k) :=
    Finset.dvd_prod_of_mem (fun k => (Polynomial.X ^ i' - Polynomial.X ^ k : Polynomial Fq))
      (Finset.mem_range.mpr hii)
  exact h1.trans (Finset.dvd_prod_of_mem
    (fun k' => ∏ k ∈ Finset.range k', (Polynomial.X ^ k' - Polynomial.X ^ k : Polynomial Fq))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi'K)))

/-! ## The induction step -/

section Step

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem smul_mem_of_poly (P : AddSubgroup (ι → Einf G lam))
    (hB : ∀ c ∈ intE G lam, ∀ v ∈ P, coeE G c • v ∈ P) (a : Polynomial Fq) {v : ι → Einf G lam}
    (hv : v ∈ P) : polyEinf G lam a • v ∈ P :=
  hB _ (polyE_mem_intE G lam a) v hv

variable {G lam}

/-- Nonzero projections of lattice vectors are not short. -/
theorem disc_proj {K : ℕ} {M : ℝ} (hM : 0 < M)
    (hpig : ∀ z : Einf G lam, ∃ i i' : ℕ, i < i' ∧ i' ≤ K ∧
      ‖polyEinf G lam (Polynomial.X ^ i' - Polynomial.X ^ i)‖ ≤ M ∧ ∃ β ∈ intE G lam,
        ‖polyEinf G lam (Polynomial.X ^ i' - Polynomial.X ^ i) * z - coeE G β‖ < 1 / 2)
    (P : AddSubgroup (ι → Einf G lam)) (hB : ∀ c ∈ intE G lam, ∀ v ∈ P, coeE G c • v ∈ P)
    {w₁ : ι → Einf G lam} (hw₁P : w₁ ∈ P) (hw₁0 : w₁ ≠ 0)
    (hmin : ∀ v ∈ P, v ≠ 0 → ‖w₁‖ ≤ ‖v‖) {j : ι} (hj0 : w₁ j ≠ 0) (hjeq : ‖w₁ j‖ = ‖w₁‖)
    {v : ι → Einf G lam} (hv : v ∈ P) (hv0 : proj G lam w₁ j v ≠ 0) :
    ‖w₁‖ / (2 * M) ≤ ‖proj G lam w₁ j v‖ := by
  by_contra hlt
  push Not at hlt
  have hμ : 0 < ‖w₁‖ := norm_pos_iff.mpr hw₁0
  obtain ⟨i, i', hii, hi'K, hbM, β, hβ, hclose⟩ := hpig (v j / w₁ j)
  set b := polyEinf G lam (Polynomial.X ^ i' - Polynomial.X ^ i)
  have hb0 : b ≠ 0 := polyEinf_ne_zero G lam (X_pow_sub_X_pow_ne_zero hii)
  set u := b • v - coeE G β • w₁ with hu
  have huP : u ∈ P := P.sub_mem (smul_mem_of_poly G lam P hB _ hv) (hB β hβ w₁ hw₁P)
  have hπu : proj G lam w₁ j u = b • proj G lam w₁ j v := by
    rw [hu, map_sub, map_smul, map_smul, proj_self w₁ j hj0, smul_zero, sub_zero]
  have huj : u j / w₁ j = b * (v j / w₁ j) - coeE G β := by
    rw [hu]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp
  have hnu : ‖u‖ < ‖w₁‖ := by
    have hd := decomp w₁ j hj0 u
    have h1 : ‖u‖ ≤ ‖proj G lam w₁ j u‖ + ‖u j / w₁ j‖ * ‖w₁‖ := by
      conv_lhs => rw [hd]
      refine (norm_add_le _ _).trans (add_le_add (norm_extz_le j _) ?_)
      rw [norm_smul]
    rw [hπu, norm_smul, huj] at h1
    have h2 : ‖b‖ * ‖proj G lam w₁ j v‖ < ‖w₁‖ / 2 := by
      calc ‖b‖ * ‖proj G lam w₁ j v‖ ≤ M * ‖proj G lam w₁ j v‖ :=
            mul_le_mul_of_nonneg_right hbM (norm_nonneg _)
        _ < M * (‖w₁‖ / (2 * M)) := mul_lt_mul_of_pos_left hlt hM
        _ = ‖w₁‖ / 2 := by field_simp
    have h3 : ‖b * (v j / w₁ j) - coeE G β‖ * ‖w₁‖ < 1 / 2 * ‖w₁‖ :=
      mul_lt_mul_of_pos_right hclose hμ
    linarith
  have hu0 : u = 0 := by
    by_contra h
    exact absurd (hmin u huP h) (not_le.mpr hnu)
  have : b • proj G lam w₁ j v = 0 := by rw [← hπu, hu0, map_zero]
  rcases smul_eq_zero.mp this with h | h
  · exact hb0 h
  · exact hv0 h

/-- The ideal `{c : c w₁ ∈ P}` is killed by `a_B` modulo `B`. -/
theorem ideal_den {K : ℕ} {M : ℝ}
    (hpig : ∀ z : Einf G lam, ∃ i i' : ℕ, i < i' ∧ i' ≤ K ∧
      ‖polyEinf G lam (Polynomial.X ^ i' - Polynomial.X ^ i)‖ ≤ M ∧ ∃ β ∈ intE G lam,
        ‖polyEinf G lam (Polynomial.X ^ i' - Polynomial.X ^ i) * z - coeE G β‖ < 1 / 2)
    (P : AddSubgroup (ι → Einf G lam)) (hB : ∀ c ∈ intE G lam, ∀ v ∈ P, coeE G c • v ∈ P)
    {w₁ : ι → Einf G lam} (hw₁P : w₁ ∈ P) (hw₁0 : w₁ ≠ 0)
    (hmin : ∀ v ∈ P, v ≠ 0 → ‖w₁‖ ≤ ‖v‖) (c : Einf G lam) (hc : c • w₁ ∈ P) :
    ∃ γ ∈ intE G lam, polyEinf G lam (aB K) * c = coeE G γ := by
  have hμ : 0 < ‖w₁‖ := norm_pos_iff.mpr hw₁0
  obtain ⟨i, i', hii, hi'K, -, β, hβ, hclose⟩ := hpig c
  set b := polyEinf G lam (Polynomial.X ^ i' - Polynomial.X ^ i)
  set u := (b * c - coeE G β) • w₁ with hu
  have huP : u ∈ P := by
    have : u = b • (c • w₁) - coeE G β • w₁ := by rw [hu, sub_smul, mul_smul]
    rw [this]
    exact P.sub_mem (smul_mem_of_poly G lam P hB _ hc) (hB β hβ w₁ hw₁P)
  have hnu : ‖u‖ < ‖w₁‖ := by
    rw [hu, norm_smul]
    calc ‖b * c - coeE G β‖ * ‖w₁‖ < 1 / 2 * ‖w₁‖ := mul_lt_mul_of_pos_right hclose hμ
      _ ≤ ‖w₁‖ := by linarith
  have hu0 : u = 0 := by
    by_contra h
    exact absurd (hmin u huP h) (not_le.mpr hnu)
  have hbc : b * c = coeE G β := by
    rcases smul_eq_zero.mp hu0 with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hw₁0
  obtain ⟨e, he⟩ := dvd_aB (Fq := Fq) hii hi'K
  refine ⟨Sec5PosCurves.polyE G lam e * β, mul_mem_intE G lam (polyE_mem_intE G lam e) hβ, ?_⟩
  rw [he, polyEinf_eq, map_mul, ← polyEinf_eq, ← polyEinf_eq, mul_comm (polyEinf G lam _),
    mul_assoc, hbc, coeE_mul, polyEinf_eq_coeE]

theorem extz_zero (j : ι) : extz G lam j 0 = 0 := by
  funext k; simp [extz]

theorem card_ne (n : ℕ) (j : ι) (h : Fintype.card ι = n + 1) :
    Fintype.card {k // k ≠ j} = n := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega

end Step

/-! ## The induction -/

theorem step (n : ℕ) (C' : ℝ) (a₀' : Polynomial Fq) (ha₀' : a₀' ≠ 0) (hC' : 0 ≤ C')
    (IH : ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι = n →
      ∀ P : AddSubgroup (ι → Einf G lam), IsLat G lam P → Concl G lam a₀' C' P) :
    ∃ (C : ℝ) (a₀ : Polynomial Fq), a₀ ≠ 0 ∧ 0 ≤ C ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
      Fintype.card ι = n + 1 → ∀ P : AddSubgroup (ι → Einf G lam), IsLat G lam P →
        Concl G lam a₀ C P := by
  classical
  obtain ⟨K, M, hM, hpig⟩ := pigeon_norm G lam
  obtain ⟨ρ, hρ0, hρ⟩ := approx_core G lam
  set D := (1 + 2 * ρ * M) * (2 * C') with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨1 + (n + 1) * D, aB K * a₀', mul_ne_zero (aB_ne_zero K) ha₀', by positivity, ?_⟩
  intro ι _ _ hcard P hP
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨w₁, hw₁P, hw₁0, hmin⟩ := exists_min_vec G lam P hP
  obtain ⟨j, hj⟩ := exists_max_coord G lam w₁ hw₁0
  have hμ : 0 < ‖w₁‖ := norm_pos_iff.mpr hw₁0
  have hj0 : w₁ j ≠ 0 := by intro h; rw [h, norm_zero] at hj; linarith
  have hjmax : ∀ k, ‖w₁ k‖ ≤ ‖w₁ j‖ := fun k => (norm_le_pi_norm w₁ k).trans hj
  have hjeq : ‖w₁ j‖ = ‖w₁‖ := le_antisymm (norm_le_pi_norm _ _) hj
  obtain ⟨hB, ⟨r, hr, hdisc⟩, ⟨R, hR⟩⟩ := hP
  set π := proj G lam w₁ j with hπ
  set P' : AddSubgroup ({k // k ≠ j} → Einf G lam) := P.map π.toAddMonoidHom with hP'def
  have hmemP' : ∀ y, y ∈ P' ↔ ∃ v ∈ P, π v = y := fun y => by
    rw [hP'def, AddSubgroup.mem_map]; rfl
  have hdisc' : ∀ y ∈ P', y ≠ 0 → ‖w₁‖ / (2 * M) ≤ ‖y‖ := by
    intro y hy hy0
    obtain ⟨v, hv, rfl⟩ := (hmemP' y).mp hy
    exact disc_proj hM hpig P hB hw₁P hw₁0 hmin hj0 hjeq hv hy0
  have hP' : IsLat G lam P' := by
    refine ⟨fun c hc y hy => ?_, ⟨‖w₁‖ / (2 * M), by positivity, hdisc'⟩, ⟨2 * R, fun y => ?_⟩⟩
    · obtain ⟨v, hv, rfl⟩ := (hmemP' y).mp hy
      exact (hmemP' _).mpr ⟨coeE G c • v, hB c hc v hv, map_smul π _ _⟩
    · obtain ⟨v, hv, hd⟩ := hR (extz G lam j y)
      refine ⟨π v, (hmemP' _).mpr ⟨v, hv, rfl⟩, ?_⟩
      have : y - π v = π (extz G lam j y - v) := by rw [map_sub, hπ, proj_extz]
      rw [this]
      exact (norm_proj_le w₁ j hjmax _).trans (by linarith)
  obtain ⟨w', hw'P, hw'li, hw'rep, hw'orth⟩ := IH _ (card_ne n j hcard) P' hP'
  have hlift : ∀ k, ∃ wk ∈ P, π wk = w' k ∧ ‖wk j / w₁ j‖ ≤ ρ := by
    intro k
    obtain ⟨v, hv, hvk⟩ := (hmemP' _).mp (hw'P k)
    obtain ⟨β, hβ, hβd⟩ := hρ (v j / w₁ j)
    refine ⟨v - coeE G β • w₁, P.sub_mem hv (hB β hβ w₁ hw₁P), ?_, ?_⟩
    · rw [map_sub, map_smul, hπ, proj_self w₁ j hj0, smul_zero, sub_zero, ← hπ, hvk]
    · have : (v - coeE G β • w₁) j / w₁ j = v j / w₁ j - coeE G β := by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp
      rw [this]; exact hβd
  choose wk hwkP hwkπ hwkz using hlift
  have hw'pos : ∀ k, ‖w₁‖ / (2 * M) ≤ ‖w' k‖ := fun k => hdisc' _ (hw'P k) (hw'li.ne_zero k)
  have hwk_norm : ∀ k, ‖wk k‖ ≤ (1 + 2 * ρ * M) * ‖w' k‖ := by
    intro k
    have hd := decomp w₁ j hj0 (wk k)
    have h1 : ‖wk k‖ ≤ ‖w' k‖ + ρ * ‖w₁‖ := by
      conv_lhs => rw [hd]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [← hπ, hwkπ k]; exact norm_extz_le j _
      · rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hwkz k) (norm_nonneg _)
    have h2 : ‖w₁‖ ≤ 2 * M * ‖w' k‖ := by
      have := hw'pos k
      rw [div_le_iff₀ (by positivity)] at this
      linarith
    nlinarith
  let wv : ι → ι → Einf G lam := fun l => if h : l = j then w₁ else wk ⟨l, h⟩
  have hwvj : wv j = w₁ := by simp [wv]
  have hwvk : ∀ k : {k // k ≠ j}, wv k = wk k := fun k => by simp [wv, k.2]
  have hsplit : ∀ c : ι → Einf G lam,
      ∑ l, c l • wv l = c j • w₁ + ∑ k : {k // k ≠ j}, c k • wk k := by
    intro c
    rw [Fintype.sum_eq_add_sum_subtype_ne _ j, hwvj]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hwvk k]
  have hπsum : ∀ c : ι → Einf G lam,
      π (∑ l, c l • wv l) = ∑ k : {k // k ≠ j}, c k • w' k := by
    intro c
    rw [hsplit, map_add, map_smul, hπ, proj_self w₁ j hj0, smul_zero, zero_add, map_sum, ← hπ]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hwkπ k]
  refine ⟨wv, fun l => ?_, ?_, fun v hv => ?_, fun c l => ?_⟩
  · by_cases h : l = j
    · subst h; rw [hwvj]; exact hw₁P
    · have := hwvk ⟨l, h⟩; simp only at this; rw [this]; exact hwkP _
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : ∀ k : {k // k ≠ j}, g k = 0 := by
      have h0 := congrArg π hg
      rw [hπsum, map_zero] at h0
      exact Fintype.linearIndependent_iff.mp hw'li (fun k => g k) h0
    have hgj : g j = 0 := by
      rw [hsplit] at hg
      have : ∑ k : {k // k ≠ j}, g k • wk k = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [hg' k, zero_smul]
      rw [this, add_zero] at hg
      rcases smul_eq_zero.mp hg with h | h
      · exact h
      · exact absurd h hw₁0
    intro l
    by_cases h : l = j
    · subst h; exact hgj
    · exact hg' ⟨l, h⟩
  · obtain ⟨b', hb'int, hb'eq⟩ := hw'rep (π v) ((hmemP' _).mpr ⟨v, hv, rfl⟩)
    set y := polyEinf G lam a₀' • v - ∑ k : {k // k ≠ j}, coeE G (b' k) • wk k with hy
    have hyP : y ∈ P := P.sub_mem (smul_mem_of_poly G lam P hB a₀' hv)
      (AddSubgroup.sum_mem _ fun k _ => hB _ (hb'int k) _ (hwkP k))
    have hπy : π y = 0 := by
      rw [hy, map_sub, map_smul, hb'eq, map_sum, sub_eq_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, hwkπ k]
    have hyc : y = (y j / w₁ j) • w₁ := by
      have hd := decomp w₁ j hj0 y
      rw [← hπ, hπy, extz_zero, zero_add] at hd
      exact hd
    obtain ⟨γ, hγ, hγeq⟩ := ideal_den hpig P hB hw₁P hw₁0 hmin (y j / w₁ j) (hyc ▸ hyP)
    let b : ι → G.E lam := fun l =>
      if h : l = j then γ else Sec5PosCurves.polyE G lam (aB K) * b' ⟨l, h⟩
    refine ⟨b, fun l => ?_, ?_⟩
    · by_cases h : l = j
      · simp only [b, h, dif_pos]; exact hγ
      · simp only [b, h, dif_neg, not_false_eq_true]
        exact mul_mem_intE G lam (polyE_mem_intE G lam _) (hb'int _)
    · rw [hsplit]
      have hbj : b j = γ := by simp [b]
      have hbk : ∀ k : {k // k ≠ j}, b k = Sec5PosCurves.polyE G lam (aB K) * b' k :=
        fun k => by simp [b, k.2]
      rw [hbj, ← hγeq]
      simp_rw [hbk, coeE_mul, ← polyEinf_eq_coeE]
      have hv' : v = (polyEinf G lam a₀')⁻¹ • (y + ∑ k : {k // k ≠ j}, coeE G (b' k) • wk k) := by
        rw [hy, sub_add_cancel, smul_smul, inv_mul_cancel₀ (polyEinf_ne_zero G lam ha₀'),
          one_smul]
      have e1 : polyEinf G lam (aB K * a₀') • v =
          polyEinf G lam (aB K) • (y + ∑ k : {k // k ≠ j}, coeE G (b' k) • wk k) := by
        rw [hy, sub_add_cancel, smul_smul, polyEinf_eq, polyEinf_eq, polyEinf_eq, map_mul]
      rw [e1, smul_add, Finset.smul_sum]
      congr 1
      · conv_lhs => rw [hyc]
        rw [smul_smul]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_smul]
  · set x := ∑ l, c l • wv l with hx
    have hπx : ‖π x‖ ≤ 2 * ‖x‖ := norm_proj_le w₁ j hjmax x
    have hk : ∀ k : {k // k ≠ j}, ‖c k‖ * ‖wk k‖ ≤ D * ‖x‖ := by
      intro k
      have h1 := hw'orth (fun k => c k) k
      rw [← hπsum] at h1
      calc ‖c k‖ * ‖wk k‖ ≤ ‖c k‖ * ((1 + 2 * ρ * M) * ‖w' k‖) :=
            mul_le_mul_of_nonneg_left (hwk_norm k) (norm_nonneg _)
        _ = (1 + 2 * ρ * M) * (‖c k‖ * ‖w' k‖) := by ring
        _ ≤ (1 + 2 * ρ * M) * (C' * ‖π x‖) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ (1 + 2 * ρ * M) * (C' * (2 * ‖x‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hπx hC') (by positivity)
        _ = D * ‖x‖ := by rw [hD]; ring
    have hx0 : 0 ≤ ‖x‖ := norm_nonneg _
    by_cases h : l = j
    · subst h
      rw [hwvj]
      have hxj : x l = c l * w₁ l + ∑ k : {k // k ≠ l}, c k * wk k l := by
        rw [hx, hsplit]; simp [Finset.sum_apply]
      have h1 : ‖c l * w₁ l‖ ≤ ‖x l‖ + ∑ k : {k // k ≠ l}, ‖c k‖ * ‖wk k‖ := by
        have : c l * w₁ l = x l - ∑ k : {k // k ≠ l}, c k * wk k l := by rw [hxj]; ring
        rw [this]
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (norm_nonneg _)
      have h2 : ∑ k : {k // k ≠ l}, ‖c k‖ * ‖wk k‖ ≤ n * (D * ‖x‖) := by
        calc _ ≤ ∑ k : {k // k ≠ l}, D * ‖x‖ := Finset.sum_le_sum fun k _ => hk k
          _ = n * (D * ‖x‖) := by
            rw [Finset.sum_const, Finset.card_univ, card_ne n l hcard, nsmul_eq_mul]
      rw [norm_mul, hjeq] at h1
      have h3 : ‖x l‖ ≤ ‖x‖ := norm_le_pi_norm _ _
      nlinarith
    · have := hwvk ⟨l, h⟩
      simp only at this
      rw [this]
      have h1 := hk ⟨l, h⟩
      have h2 : 0 ≤ (1 + n * D) * ‖x‖ := by positivity
      have h3 : D * ‖x‖ + (1 + n * D) * ‖x‖ = (1 + (n + 1) * D) * ‖x‖ := by ring
      linarith

theorem reduced_gen (n : ℕ) : ∃ (C : ℝ) (a₀ : Polynomial Fq), a₀ ≠ 0 ∧ 0 ≤ C ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι = n →
      ∀ P : AddSubgroup (ι → Einf G lam), IsLat G lam P → Concl G lam a₀ C P := by
  induction n with
  | zero =>
    refine ⟨0, 1, one_ne_zero, le_rfl, fun ι _ _ hcard P hP => ?_⟩
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    refine ⟨fun l => isEmptyElim l, fun l => isEmptyElim l, linearIndependent_empty_type,
      fun v hv => ⟨fun l => isEmptyElim l, fun l => isEmptyElim l, ?_⟩, fun c l => isEmptyElim l⟩
    rw [Subsingleton.elim v 0, smul_zero]
    simp
  | succ n ih =>
    obtain ⟨C', a₀', ha₀', hC', hIH⟩ := ih
    exact step G lam n C' a₀' ha₀' hC' hIH

end

end ZilberPinkCurves.ReducedLattice
