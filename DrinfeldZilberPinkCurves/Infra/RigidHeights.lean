module

public import DrinfeldZilberPinkCurves.Proofs.CurveHeight
public import DrinfeldZilberPinkCurves.Infra.IndepRel

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false

/-!
# Height comparisons on a curve for `prop:rigid`

Helpers of leaf D-RIGID: on an irreducible curve `Γ`, the Weil heights of the values of finitely
many polynomials are bounded linearly by the height of a nonconstant coordinate, and conversely
when one of the polynomials is nonconstant (from `CurveHeight.height_cmp`, the height machine).
Then a two-sided linear comparison of sequences gives eventual multiplicative bounds.
-/

universe v w

namespace ZilberPinkCurves.RigidHeights

open DenisAxSchanuel WeakZilberPink ZilberPink ZilberPinkLowDim ZilberPinkLowDim.Sec5 Filter MvPolynomial
open scoped Topology

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

local notation "hS" => ZilberPink.Infra.FFHeight.stdHeight Fq Kb

/-- One polynomial: `h(g(y)) ≤ A h(y_j) + B` on `Γ`, for a nonconstant coordinate `y_j`. -/
theorem curve_one_le {N : ℕ} (Γ : Set (Fin N → Kb)) (hΓ : IsIrred Γ) (hd : varDim Γ = 1)
    (j : Fin N) (hj : 0 < genDeg Γ (fun _ : Unit => (X j : MvPolynomial (Fin N) Kb)))
    (g : MvPolynomial (Fin N) Kb) :
    ∃ A B : ℝ, 0 ≤ A ∧ ∀ y ∈ Γ, hS (eval y g) ≤ A * hS (y j) + B := by
  by_cases h0 : genDeg Γ (fun _ : Unit => g) = 0
  · obtain ⟨z, hz⟩ := (CurveHeight.genDeg_eq_zero_iff Γ hΓ hd g).1 h0
    exact ⟨0, hS z, le_rfl, fun y hy => by rw [hz y hy]; simp⟩
  · have hpos : 0 < genDeg Γ (fun _ : Unit => g) := Nat.pos_of_ne_zero h0
    obtain ⟨C, hC⟩ := CurveHeight.height_cmp (Fq := Fq) Γ hΓ hd (X j) g hj hpos 1 one_pos
    set dj : ℝ := (genDeg Γ (fun _ : Unit => (X j : MvPolynomial (Fin N) Kb)) : ℝ)
    set dg : ℝ := (genDeg Γ (fun _ : Unit => g) : ℝ)
    have hdj : 0 < dj := Nat.cast_pos.2 hj
    refine ⟨2 * dg / dj, C / dj, by positivity, fun y hy => ?_⟩
    have h1 := hC y hy
    rw [eval_X] at h1
    rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ hdj]
    nlinarith

/-- `∑_k h(g_k(y)) ≤ A h(y_j) + B` on `Γ`. -/
theorem curve_sum_le {N m : ℕ} (Γ : Set (Fin N → Kb)) (hΓ : IsIrred Γ) (hd : varDim Γ = 1)
    (j : Fin N) (hj : 0 < genDeg Γ (fun _ : Unit => (X j : MvPolynomial (Fin N) Kb)))
    (g : Fin m → MvPolynomial (Fin N) Kb) :
    ∃ A B : ℝ, 0 < A ∧ ∀ y ∈ Γ, ∑ k, hS (eval y (g k)) ≤ A * hS (y j) + B := by
  have := fun k => curve_one_le (Fq := Fq) Γ hΓ hd j hj (g k)
  choose A B hA hAB using this
  refine ⟨1 + ∑ k, A k, ∑ k, B k,
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun k _ => hA k), fun y hy => ?_⟩
  have h1 : ∑ k, hS (eval y (g k)) ≤ ∑ k, (A k * hS (y j) + B k) :=
    Finset.sum_le_sum fun k _ => hAB k y hy
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h1
  have h2 := ZilberPink.Infra.FFHeight.stdHeight_nonneg (Fq := Fq) (y j)
  nlinarith

/-- `h(y_j) ≤ A ∑_k h(g_k(y)) + B` on `Γ` when some `g_{k₀}` is nonconstant. -/
theorem curve_le_sum {N m : ℕ} (Γ : Set (Fin N → Kb)) (hΓ : IsIrred Γ) (hd : varDim Γ = 1)
    (j : Fin N) (hj : 0 < genDeg Γ (fun _ : Unit => (X j : MvPolynomial (Fin N) Kb)))
    (g : Fin m → MvPolynomial (Fin N) Kb) (k₀ : Fin m)
    (hk₀ : 0 < genDeg Γ (fun _ : Unit => g k₀)) :
    ∃ A B : ℝ, 0 < A ∧ ∀ y ∈ Γ, hS (y j) ≤ A * ∑ k, hS (eval y (g k)) + B := by
  obtain ⟨C, hC⟩ := CurveHeight.height_cmp (Fq := Fq) Γ hΓ hd (g k₀) (X j) hk₀ hj 1 one_pos
  set dj : ℝ := (genDeg Γ (fun _ : Unit => (X j : MvPolynomial (Fin N) Kb)) : ℝ)
  set dg : ℝ := (genDeg Γ (fun _ : Unit => g k₀) : ℝ)
  have hdj : 0 < dj := Nat.cast_pos.2 hj
  have hdg : 0 < dg := Nat.cast_pos.2 hk₀
  refine ⟨2 * dj / dg, C / dg, by positivity, fun y hy => ?_⟩
  have h1 := hC y hy
  rw [eval_X] at h1
  have hsum : hS (eval y (g k₀)) ≤ ∑ k, hS (eval y (g k)) :=
    Finset.single_le_sum (f := fun k => hS (eval y (g k)))
      (fun k _ => ZilberPink.Infra.FFHeight.stdHeight_nonneg (Fq := Fq) _) (Finset.mem_univ k₀)
  rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ hdg]
  nlinarith

/-- Two-sided linear comparison with `M → ∞` gives eventual multiplicative bounds. -/
theorem cmp_eventually {U : Ultrafilter ℕ} {M a : ℕ → ℝ} (hM : Tendsto M (U : Filter ℕ) atTop)
    {A B A' B' : ℝ} (hA : 0 < A) (hA' : 0 < A')
    (h1 : ∀ᶠ i in (U : Filter ℕ), a i ≤ A * M i + B)
    (h2 : ∀ᶠ i in (U : Filter ℕ), M i ≤ A' * a i + B') :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ i in (U : Filter ℕ), c₁ * M i ≤ a i ∧ a i ≤ c₂ * M i := by
  refine ⟨1 / (2 * A'), A + 1, by positivity, by positivity, ?_⟩
  have h3 := hM.eventually_ge_atTop (max (|B|) (2 * |B'|))
  filter_upwards [h1, h2, h3] with i hi1 hi2 hi3
  have hb1 : |B| ≤ M i := le_trans (le_max_left _ _) hi3
  have hb2 : 2 * |B'| ≤ M i := le_trans (le_max_right _ _) hi3
  have hB := le_abs_self B
  have hB' := le_abs_self B'
  constructor
  · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith
  · nlinarith

end

end ZilberPinkCurves.RigidHeights
