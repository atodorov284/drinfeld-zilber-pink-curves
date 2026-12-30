module

public import DrinfeldZilberPinkCurves.Infra.CurveFF
public import DrinfeldZilberPinkCurves.Infra.CurveHeightRR
public import DrinfeldZilberPinkCurves.Infra.CurveHeightPoint

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# `height_cmp`: height comparison on a curve (`lem:curveheight`), assembly

Transfer of the function-field relations of `CurveHeightRR` to pointwise relations on `Γ`, then
`CurveHeightPoint.point_height_bound` and the choice of `A, B, N`.
-/

universe v w

namespace ZilberPinkCurves.CurveHeightCmp

open ZilberPinkLowDim ZilberPinkLowDim.Sec5 TauCeti ZilberPink.Infra.FFHeight
open scoped IntermediateField

noncomputable section

variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] {N : ℕ} (Γ : Set (Fin N → Kb))
  [Fact (MvPolynomial.vanishingIdeal Kb Γ).IsPrime]

/-- Pointwise form of the expansion `φ g^i = ∑ c f^j a_t`. -/
theorem transfer_R1 (Q P0 g f : MvPolynomial (Fin N) Kb) {T J : ℕ} (P : Fin T → MvPolynomial (Fin N) Kb)
    (hQ : toFun Γ Q ≠ 0) (i : ℕ) (c : ℕ → Fin T → Kb)
    (h : toFun Γ P0 / toFun Γ Q * toFun Γ g ^ i =
      ∑ j ∈ Finset.range J, ∑ t, c j t • (toFun Γ f ^ j * (toFun Γ (P t) / toFun Γ Q)))
    (y : Fin N → Kb) (hy : y ∈ Γ) (hyQ : MvPolynomial.eval y Q ≠ 0) :
    MvPolynomial.eval y P0 / MvPolynomial.eval y Q * MvPolynomial.eval y g ^ i =
      ∑ j ∈ Finset.range J, ∑ t, c j t * MvPolynomial.eval y f ^ j *
        (MvPolynomial.eval y (P t) / MvPolynomial.eval y Q) := by
  set X : MvPolynomial (Fin N) Kb := P0 * g ^ i - ∑ j ∈ Finset.range J, ∑ t,
    MvPolynomial.C (c j t) * f ^ j * P t with hX
  have hXF : toFun Γ X = 0 := by
    have h1 : CurveFF.toFunAlg Γ X = CurveFF.toFunAlg Γ P0 * CurveFF.toFunAlg Γ g ^ i -
        ∑ j ∈ Finset.range J, ∑ t, algebraMap Kb (funField Γ) (c j t) *
          CurveFF.toFunAlg Γ f ^ j * CurveFF.toFunAlg Γ (P t) := by
      simp only [hX, map_sub, map_mul, map_pow, map_sum, ← MvPolynomial.algebraMap_eq,
        AlgHom.commutes]
    have h2 := congrArg (· * toFun Γ Q) h
    simp only [Finset.sum_mul] at h2
    have h3 : ∀ j t, c j t • (toFun Γ f ^ j * (toFun Γ (P t) / toFun Γ Q)) * toFun Γ Q =
        algebraMap Kb (funField Γ) (c j t) * toFun Γ f ^ j * toFun Γ (P t) := by
      intro j t
      rw [Algebra.smul_def]
      field_simp
    simp only [h3] at h2
    have h4 : toFun Γ P0 / toFun Γ Q * toFun Γ g ^ i * toFun Γ Q = toFun Γ P0 * toFun Γ g ^ i := by
      field_simp
    rw [h4] at h2
    change CurveFF.toFunAlg Γ X = 0
    rw [h1]
    exact sub_eq_zero.2 h2
  have hev := CurveFF.eval_eq_zero_of_toFun_eq_zero Γ hXF y hy
  simp only [hX, map_sub, map_mul, map_pow, map_sum, MvPolynomial.eval_C] at hev
  rw [sub_eq_zero] at hev
  rw [div_mul_eq_mul_div, hev, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

/-- Pointwise form of the monic equation of `a_t`. -/
theorem transfer_R2 (Q Pt f : MvPolynomial (Fin N) Kb) {m : ℕ} (π : ℕ → Polynomial Kb)
    (hQ : toFun Γ Q ≠ 0)
    (h : (toFun Γ Pt / toFun Γ Q) ^ m + ∑ k ∈ Finset.range m,
      Polynomial.aeval (toFun Γ f) (π k) * (toFun Γ Pt / toFun Γ Q) ^ k = 0)
    (y : Fin N → Kb) (hy : y ∈ Γ) (hyQ : MvPolynomial.eval y Q ≠ 0) :
    (MvPolynomial.eval y Pt / MvPolynomial.eval y Q) ^ m + ∑ k ∈ Finset.range m,
      (π k).eval (MvPolynomial.eval y f) * (MvPolynomial.eval y Pt / MvPolynomial.eval y Q) ^ k = 0 := by
  set X : MvPolynomial (Fin N) Kb := Pt ^ m + ∑ k ∈ Finset.range m,
    Polynomial.aeval f (π k) * Pt ^ k * Q ^ (m - k) with hX
  have hXF : toFun Γ X = 0 := by
    have h1 : CurveFF.toFunAlg Γ X = toFun Γ Pt ^ m + ∑ k ∈ Finset.range m,
        Polynomial.aeval (toFun Γ f) (π k) * toFun Γ Pt ^ k * toFun Γ Q ^ (m - k) := by
      simp only [hX, map_add, map_mul, map_pow, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Polynomial.aeval_algHom_apply (CurveFF.toFunAlg Γ) f (π k)]
      rfl
    have h2 : toFun Γ Q ^ m * ((toFun Γ Pt / toFun Γ Q) ^ m + ∑ k ∈ Finset.range m,
        Polynomial.aeval (toFun Γ f) (π k) * (toFun Γ Pt / toFun Γ Q) ^ k) = 0 := by
      rw [h, mul_zero]
    have h3 : toFun Γ Q ^ m * ((toFun Γ Pt / toFun Γ Q) ^ m + ∑ k ∈ Finset.range m,
        Polynomial.aeval (toFun Γ f) (π k) * (toFun Γ Pt / toFun Γ Q) ^ k) =
        toFun Γ Pt ^ m + ∑ k ∈ Finset.range m,
        Polynomial.aeval (toFun Γ f) (π k) * toFun Γ Pt ^ k * toFun Γ Q ^ (m - k) := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      · rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hQ)]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hkm : k ≤ m := (Finset.mem_range.mp hk).le
        have : toFun Γ Q ^ m = toFun Γ Q ^ k * toFun Γ Q ^ (m - k) := by
          rw [← pow_add]; congr 1; omega
        rw [this, div_pow]
        field_simp
    change CurveFF.toFunAlg Γ X = 0
    rw [h1, ← h3, h2]
  have hev := CurveFF.eval_eq_zero_of_toFun_eq_zero Γ hXF y hy
  have hev' : MvPolynomial.eval y Pt ^ m + ∑ k ∈ Finset.range m,
      (π k).eval (MvPolynomial.eval y f) * MvPolynomial.eval y Pt ^ k *
        MvPolynomial.eval y Q ^ (m - k) = 0 := by
    have e : ∀ k, MvPolynomial.eval y (Polynomial.aeval f (π k)) =
        (π k).eval (MvPolynomial.eval y f) := by
      intro k
      have := Polynomial.aeval_algHom_apply (MvPolynomial.aeval y : MvPolynomial (Fin N) Kb →ₐ[Kb] Kb)
        f (π k)
      simpa [MvPolynomial.coe_aeval_eq_eval, Polynomial.coe_aeval_eq_eval] using this.symm
    simpa only [hX, map_add, map_mul, map_pow, map_sum, e] using hev
  have hQ0 : MvPolynomial.eval y Q ^ m ≠ 0 := pow_ne_zero _ hyQ
  have : (MvPolynomial.eval y Pt / MvPolynomial.eval y Q) ^ m + ∑ k ∈ Finset.range m,
      (π k).eval (MvPolynomial.eval y f) * (MvPolynomial.eval y Pt / MvPolynomial.eval y Q) ^ k =
      (MvPolynomial.eval y Pt ^ m + ∑ k ∈ Finset.range m,
      (π k).eval (MvPolynomial.eval y f) * MvPolynomial.eval y Pt ^ k *
        MvPolynomial.eval y Q ^ (m - k)) / MvPolynomial.eval y Q ^ m := by
    rw [add_div, Finset.sum_div, div_pow]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkm : k ≤ m := (Finset.mem_range.mp hk).le
    have : MvPolynomial.eval y Q ^ m = MvPolynomial.eval y Q ^ k * MvPolynomial.eval y Q ^ (m - k) := by
      rw [← pow_add]; congr 1; omega
    rw [this, div_pow]
    field_simp
  rw [this, hev', zero_div]

section Main

variable {Fq : Type w} [Field Fq] [Fintype Fq] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

theorem height_cmp_main (hΓ : WeakZilberPink.IsIrred Γ) (hv : vdim Γ = 1)
    (f g : MvPolynomial (Fin N) Kb)
    (hf : 0 < genDeg Γ (fun _ : Unit => f)) (hg : 0 < genDeg Γ (fun _ : Unit => g))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ y ∈ Γ, (genDeg Γ (fun _ : Unit => f) : ℝ) * stdHeight Fq Kb (MvPolynomial.eval y g) ≤
      (1 + ε) * (genDeg Γ (fun _ : Unit => g) : ℝ) * stdHeight Fq Kb (MvPolynomial.eval y f) + C := by
  classical
  have hF := CurveFF.isFunctionField Γ hv
  have htf := CurveFF.transcendental_of_genDeg_pos Γ hΓ hv f hf
  have htg := CurveFF.transcendental_of_genDeg_pos Γ hΓ hv g hg
  have hf0 : toFun Γ f ≠ 0 := fun h => htf (h ▸ isAlgebraic_zero)
  have hg0 : toFun Γ g ≠ 0 := fun h => htg (h ▸ isAlgebraic_zero)
  let fU : (funField Γ)ˣ := Units.mk0 _ hf0
  let gU : (funField Γ)ˣ := Units.mk0 _ hg0
  have htfU : Transcendental Kb (fU : funField Γ) := htf
  have htgU : Transcendental Kb (gU : funField Γ) := htg
  obtain ⟨N0, T, a, m, π, s₀, hN0, hm, hπdeg, hmon, hexp⟩ :=
    CurveHeightRR.exists_integral_data hF fU htfU
  set df : ℕ := genDeg Γ (fun _ : Unit => f) with hdf
  set dg : ℕ := genDeg Γ (fun _ : Unit => g) with hdg
  have hdfF : df = Module.finrank (Kb⟮(fU : funField Γ)⟯) (funField Γ) :=
    CurveFF.genDeg_eq_finrank Γ hΓ f
  have hdgF : dg = Module.finrank (Kb⟮(gU : funField Γ)⟯) (funField Γ) :=
    CurveFF.genDeg_eq_finrank Γ hΓ g
  set gen : ℕ := genus Kb (funField Γ) with hgen
  have hdfR : (0 : ℝ) < df := by exact_mod_cast hf
  have hdgR : (0 : ℝ) < dg := by exact_mod_cast hg
  set M : ℕ := ⌈(1 + (s₀ : ℝ)) / (ε * dg)⌉₊ + 1 with hM
  have hMge : (1 + (s₀ : ℝ)) ≤ M * (ε * dg) := by
    have h1 := Nat.le_ceil ((1 + (s₀ : ℝ)) / (ε * dg))
    have h2 : (1 + (s₀ : ℝ)) / (ε * dg) ≤ M := by
      rw [hM]; push_cast; linarith
    rw [div_le_iff₀ (by positivity)] at h2
    exact h2
  set A : ℕ := dg * M + 1 with hA
  set B : ℕ := df * M with hB
  set Nn : ℕ := max N0 (gen + 1) with hNn
  have hNn1 : 1 ≤ Nn := by omega
  have hdegcond : (gen : ℤ) ≤ ((Nn * A : ℕ) : ℤ) *
      (Module.finrank (Kb⟮(fU : funField Γ)⟯) (funField Γ) : ℤ) -
      ((Nn * B : ℕ) : ℤ) * (Module.finrank (Kb⟮(gU : funField Γ)⟯) (funField Γ) : ℤ) := by
    rw [← hdfF, ← hdgF]
    have e : ((Nn * A : ℕ) : ℤ) * df - ((Nn * B : ℕ) : ℤ) * dg = Nn * df := by
      push_cast [hA, hB]; ring
    rw [e]
    have : (gen : ℤ) ≤ Nn := by have : gen + 1 ≤ Nn := le_max_right _ _; omega
    have h2 : (1 : ℤ) ≤ df := by exact_mod_cast hf
    nlinarith
  obtain ⟨φ, hφ0, hφ⟩ := CurveHeightRR.exists_phi hF fU gU htfU htgU A B Nn hdegcond
  set NB : ℕ := Nn * B with hNB
  set J : ℕ := Nn * A - N0 + 1 with hJ
  have hN0A : N0 ≤ Nn * A := by
    have : N0 ≤ Nn := le_max_left _ _
    have h2 : 1 ≤ A := by omega
    nlinarith
  have hcl : ∀ i, ∃ c : ℕ → Fin T → Kb, i ≤ NB → φ * (toFun Γ g) ^ i =
      ∑ j ∈ Finset.range J, ∑ t, c j t • ((toFun Γ f) ^ j * a t) := by
    intro i
    by_cases hi : i ≤ NB
    · obtain ⟨c, hc⟩ := hexp (Nn * A) hN0A (φ * (toFun Γ g) ^ i) (hφ i hi)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose cc hcc using hcl
  let c' : ℕ → ℕ → Fin T → Kb := fun i j t => if i ≤ NB ∧ j < J then cc i j t else 0
  let π' : Fin T → ℕ → Polynomial Kb := fun t k => if k < m t then π t k else 0
  obtain ⟨Q, P, hQ, hx⟩ := CurveFF.exists_common_denom Γ (Fin.cons φ a : Fin (T + 1) → funField Γ)
  have hφeq : φ = toFun Γ (P 0) / toFun Γ Q := by simpa using hx 0
  have haeq : ∀ t, a t = toFun Γ (P t.succ) / toFun Γ Q := fun t => by simpa using hx t.succ
  have hP0 : toFun Γ (P 0) ≠ 0 := by
    intro h; apply hφ0; rw [hφeq, h, zero_div]
  have hQ' := CurveFF.not_all_eval_zero_of_toFun_ne Γ hQ
  have hP0' := CurveFF.not_all_eval_zero_of_toFun_ne Γ hP0
  set E : Set (Fin N → Kb) := {y | y ∈ Γ ∧ MvPolynomial.eval y Q = 0} ∪
    {y | y ∈ Γ ∧ MvPolynomial.eval y (P 0) = 0} with hE
  have hEfin : E.Finite :=
    (CurveFF.finite_zeros Γ hv Q hQ').union (CurveFF.finite_zeros Γ hv (P 0) hP0')
  set M0 : ℕ := Finset.univ.sup m + 1 with hM0
  set S : Finset Kb := insert 0 (
    ((Finset.range (NB + 1)) ×ˢ (Finset.range J) ×ˢ (Finset.univ : Finset (Fin T))).image
      (fun x => cc x.1 x.2.1 x.2.2) ∪
    ((Finset.univ : Finset (Fin T)) ×ˢ (Finset.range M0) ×ˢ (Finset.range (s₀ + 1))).image
      (fun x => (π x.1 x.2.1).coeff x.2.2)) with hS
  have hcS : ∀ i j t, c' i j t ∈ S := by
    intro i j t
    by_cases hb : i ≤ NB ∧ j < J
    · simp only [c', if_pos hb, hS, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      refine Or.inr (Or.inl ⟨(i, j, t), ?_, rfl⟩)
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
      exact ⟨by omega, hb.2⟩
    · simp only [c', if_neg hb, hS, Finset.mem_insert, true_or]
  have hπS : ∀ t k n, (π' t k).coeff n ∈ S := by
    intro t k n
    by_cases hk : k < m t
    · simp only [π', if_pos hk]
      by_cases hn : n ≤ s₀
      · have hkM : k < M0 := by
          have : m t ≤ Finset.univ.sup m := Finset.le_sup (f := m) (Finset.mem_univ t)
          omega
        simp only [hS, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
        refine Or.inr (Or.inr ⟨(t, k, n), ?_, rfl⟩)
        simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ, true_and]
        exact ⟨hkM, by omega⟩
      · have : (π t k).coeff n = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hπdeg t k hk) (by omega))
        simp only [this, hS, Finset.mem_insert, true_or]
    · simp only [π', if_neg hk, Polynomial.coeff_zero, hS, Finset.mem_insert, true_or]
  have hpt : ∀ y ∈ Γ, y ∉ E →
      (NB : ℝ) * stdHeight Fq Kb (MvPolynomial.eval y g) -
        2 * ∑ s ∈ S, stdHeight Fq Kb s ≤
      ((J - 1 + s₀ : ℕ) : ℝ) * stdHeight Fq Kb (MvPolynomial.eval y f) := by
    intro y hy hyE
    have hyQ : MvPolynomial.eval y Q ≠ 0 := fun h => hyE (Or.inl ⟨hy, h⟩)
    have hyP : MvPolynomial.eval y (P 0) ≠ 0 := fun h => hyE (Or.inr ⟨hy, h⟩)
    refine CurveHeightPoint.point_height_bound (Fq := Fq) S
      (Finset.univ.image fun t : Fin T => MvPolynomial.eval y (P t.succ) / MvPolynomial.eval y Q)
      (MvPolynomial.eval y f) (MvPolynomial.eval y g)
      (MvPolynomial.eval y (P 0) / MvPolynomial.eval y Q) (div_ne_zero hyP hyQ) m hm s₀
      (fun t => MvPolynomial.eval y (P t.succ) / MvPolynomial.eval y Q) c' π' ?_ ?_ ?_ (by omega)
      (fun t => Finset.mem_image_of_mem _ (Finset.mem_univ t)) hcS hπS
    · intro t k hk
      simp only [π', if_pos hk]
      exact hπdeg t k hk
    · intro i hi
      have h1 := hcc i hi
      rw [hφeq] at h1
      simp only [haeq] at h1
      have h2 := transfer_R1 Γ Q (P 0) g f (fun t => P t.succ) hQ i (cc i) h1 y hy hyQ
      rw [h2]
      refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun t _ => ?_
      simp only [c', if_pos (And.intro hi (Finset.mem_range.mp hj))]
    · intro t
      have h1 := hmon t
      simp only [haeq t] at h1
      have h2 := transfer_R2 Γ Q (P t.succ) f (m := m t) (π t) hQ h1 y hy hyQ
      rw [← h2]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [π', if_pos (Finset.mem_range.mp hk)]
  set Cs : ℝ := 2 * ∑ s ∈ S, stdHeight Fq Kb s with hCs
  have hNnM : (0 : ℝ) < Nn * M := by
    have : 1 ≤ M := by omega
    have h1 : (1 : ℝ) ≤ Nn := by exact_mod_cast hNn1
    have h2 : (1 : ℝ) ≤ M := by exact_mod_cast this
    positivity
  have hmain : ∀ y ∈ Γ, y ∉ E →
      (df : ℝ) * stdHeight Fq Kb (MvPolynomial.eval y g) ≤
        (1 + ε) * dg * stdHeight Fq Kb (MvPolynomial.eval y f) + Cs / (Nn * M) := by
    intro y hy hyE
    have h1 := hpt y hy hyE
    have hJle : ((J - 1 + s₀ : ℕ) : ℝ) ≤ (Nn : ℝ) * dg * M + Nn + s₀ := by
      have : J - 1 + s₀ ≤ Nn * dg * M + Nn + s₀ := by
        have : J - 1 ≤ Nn * A := by omega
        have e : Nn * A = Nn * dg * M + Nn := by rw [hA]; ring
        omega
      exact_mod_cast this
    have hha := stdHeight_nonneg (Fq := Fq) (Kb := Kb) (MvPolynomial.eval y f)
    have hNB : (NB : ℝ) = Nn * df * M := by rw [hNB, hB]; push_cast; ring
    have hNn1' : (1 : ℝ) ≤ Nn := by exact_mod_cast hNn1
    have hs0 : (0 : ℝ) ≤ s₀ := Nat.cast_nonneg _
    have hkey : (Nn : ℝ) + s₀ ≤ Nn * M * ε * dg := by
      have := mul_le_mul_of_nonneg_left hMge (by positivity : (0 : ℝ) ≤ Nn)
      nlinarith
    have h2 : ((J - 1 + s₀ : ℕ) : ℝ) * stdHeight Fq Kb (MvPolynomial.eval y f) ≤
        ((Nn : ℝ) * dg * M + Nn * M * ε * dg) * stdHeight Fq Kb (MvPolynomial.eval y f) := by
      refine mul_le_mul_of_nonneg_right ?_ hha
      linarith
    rw [hNB] at h1
    set X := stdHeight Fq Kb (MvPolynomial.eval y f) with hX
    set Yg := stdHeight Fq Kb (MvPolynomial.eval y g) with hYg
    have e1 : ((Nn : ℝ) * dg * M + Nn * M * ε * dg) * X = (Nn * M : ℝ) * ((1 + ε) * dg * X) := by ring
    have h4 : (Nn * M : ℝ) * (df * Yg) ≤ (Nn * M : ℝ) * ((1 + ε) * dg * X) + Cs := by
      have e2 : (Nn : ℝ) * df * M * Yg = (Nn * M : ℝ) * (df * Yg) := by ring
      linarith
    have h5 : (Nn * M : ℝ) * (df * Yg) ≤
        (Nn * M : ℝ) * ((1 + ε) * dg * X + Cs / (Nn * M)) := by
      rw [mul_add, mul_div_cancel₀ _ hNnM.ne']
      exact h4
    exact le_of_mul_le_mul_left h5 hNnM
  obtain ⟨BE, hBE⟩ := (hEfin.image (fun y => (df : ℝ) * stdHeight Fq Kb (MvPolynomial.eval y g) -
    (1 + ε) * dg * stdHeight Fq Kb (MvPolynomial.eval y f))).bddAbove
  refine ⟨max (Cs / (Nn * M)) BE, fun y hy => ?_⟩
  by_cases hyE : y ∈ E
  · have := hBE (Set.mem_image_of_mem _ hyE)
    have := le_max_right (Cs / (Nn * M)) BE
    linarith
  · have := hmain y hy hyE
    have := le_max_left (Cs / (Nn * M)) BE
    linarith

end Main

end

end ZilberPinkCurves.CurveHeightCmp
