module

public import DrinfeldZilberPinkCurves.Infra.HasseVarHeights
public import DrinfeldZilberPinkLowDim.Proofs.Sec9HasseHeight
public import DrinfeldZilberPinkLowDim.Infra.Sec9Defs

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-!
# Hasse derivatives of a vector of elements of `K` (for `lem:hassevar`)

`hasse_vec_K`: for `b_i ∈ K` regular outside a finite set `T` of places, the projective height of the
vector `(D^{(a)} b_i)_{i, a ≤ ν}` is at most `h(1 : b) + ν (log q / [K : F]) deg T + C`, with `C`
independent of `b` and `T`. Proof: `h(1 : x) = (log q / [K : F]) deg D(x)` with the pole divisor
`D(x)_P = max_i ord⁻_P x_i`, and the local bound `Sec9Proofs.hasse_poles_le`.
-/

universe u v w

namespace ZilberPinkCurves.HasseVar

open ZilberPinkLowDim ZilberPinkLowDim.Sec5 ZilberPinkLowDim.Sec9Proofs ZilberPinkLowDim.Sec9Draft
  ZilberPink.Infra.FFHeight TauCeti IntermediateField Module

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb] [Algebra Fq Kb] [IsScalarTower Fq (RatFunc Fq) Kb]

/-- The Hasse derivatives `D^{(a)} b_i`, `a ≤ ν`, indexed by `Fin (n (ν+1))`. -/
def hvec (K : IntermediateField (RatFunc Fq) Kb) (D : HasseStr ℤ (Ksep K)) (ν : ℕ) {n : ℕ}
    (b : Fin n → Kb) : Fin (n * (ν + 1)) → Kb :=
  fun r => hasseKb K D ((finProdFinEquiv.symm r).2 : ℕ) (b (finProdFinEquiv.symm r).1)

variable (K : IntermediateField (RatFunc Fq) Kb) [FiniteDimensional (RatFunc Fq) K]

/-- `D^{(a)}` of an element of `K`, as an element of `K`. -/
theorem hasseKb_of_K (D : HasseStr ℤ (Ksep K)) (a : ℕ) (x : K) :
    hasseKb K D a (x : Kb) = hasseKK K D a x := by
  unfold hasseKb hasseKK
  rw [dif_pos (mem_ksep_of_mem K x.2)]
  rfl

theorem pH_of_K {N : ℕ} (x : Fin N → K) :
    pH Fq Kb (fun m => (x m : Kb)) =
      Real.log (Fintype.card Fq) *
        (Divisor.degree (GraphHeight.poleDiv (hFK K) (fun o : Option (Fin N) => o.elim 1 x)) : ℝ) /
          finrank (RatFunc Fq) K := by
  have hc : (1 : ℝ) < Fintype.card Fq := one_lt_card Fq
  unfold pH
  rw [GraphHeight.absProjHeight_eq_of_le (IsFunctionField.ratFunc Fq) (Fintype.card Fq : ℝ) hc _ K
    (fun m => (x m).2)]
  have hfun : (fun o : Option (Fin N) => o.elim (1 : K) fun m => (⟨(x m : Kb), (x m).2⟩ : K)) =
      fun o => o.elim 1 x := by
    funext o; cases o <;> rfl
  rw [hfun, GraphHeight.logHeight_eq_degree_poleDiv (hFK K) (Fintype.card Fq : ℝ) hc _ rfl]

theorem degree_indicator (T : Finset (Place Fq K)) :
    Divisor.degree (∑ P ∈ T, (Finsupp.single P (1 : ℤ) : Divisor Fq K)) =
      ∑ P ∈ T, (P.degree : ℤ) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Divisor.degree_apply, Finsupp.sum_single_index (by simp)]
  simp

/-- **Hasse derivatives of a vector of elements of `K`.** -/
theorem hasse_vec_K (t₀ : Kb) (ht₀ : IsSeparating Fq K t₀) (D : HasseStr ℤ (Ksep K))
    (hD : D.IsTaylor (algebraMap K (Ksep K) ⟨t₀, ht₀.1⟩)) (ν : ℕ) :
    ∃ C : ℝ, ∀ (n : ℕ) (b : Fin n → K) (T : Finset (Place Fq K)),
      (∀ P ∉ T, ∀ i, 0 ≤ P.ord (b i)) →
        pH Fq Kb (hvec K D ν (fun i => (b i : Kb))) ≤
          pH Fq Kb (fun i => (b i : Kb)) +
            ν * (Real.log (Fintype.card Fq) / Module.finrank (RatFunc Fq) K) *
              ∑ P ∈ T, (P.degree : ℝ) + C := by
  classical
  choose C0 hC0 using fun a : ℕ => hasse_poles_le K t₀ ht₀ D hD a
  set Ctot : Divisor Fq K := ∑ a ∈ Finset.range (ν + 1), (C0 a)⁺ with hCtot
  have hCcoeff : ∀ P : Place Fq K, Ctot.coeff P = ∑ a ∈ Finset.range (ν + 1), (C0 a P ⊔ 0) := by
    intro P
    show (∑ a ∈ Finset.range (ν + 1), (C0 a)⁺) P = _
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact AlgebraicGeometry.WeilDivisor.coeff_posPart (C0 a) P
  have hCle : ∀ a ≤ ν, ∀ P : Place Fq K, (C0 a).coeff P ≤ Ctot.coeff P := by
    intro a ha P
    rw [hCcoeff]
    have h1 : C0 a P ⊔ 0 ≤ ∑ a' ∈ Finset.range (ν + 1), (C0 a' P ⊔ 0) :=
      Finset.single_le_sum (f := fun a' => C0 a' P ⊔ 0) (fun _ _ => le_sup_right)
        (Finset.mem_range.2 (by omega))
    exact (le_sup_left).trans h1
  have hC0nn : ∀ P : Place Fq K, 0 ≤ Ctot.coeff P := by
    intro P; rw [hCcoeff]; exact Finset.sum_nonneg fun a _ => le_sup_right
  refine ⟨Real.log (Fintype.card Fq) / finrank (RatFunc Fq) K * (Divisor.degree Ctot : ℝ), ?_⟩
  intro n b T hT
  let N := n * (ν + 1)
  let uK : Fin N → K := fun r =>
    ⟨hasseKK K D ((finProdFinEquiv.symm r).2 : ℕ) (b (finProdFinEquiv.symm r).1),
      hasse_mem K t₀ ht₀ D hD _ _⟩
  have hu : hvec K D ν (fun i => (b i : Kb)) = fun r => (uK r : Kb) := by
    funext r; simp only [hvec, uK]; exact hasseKb_of_K K D _ _
  rw [hu, pH_of_K K uK, pH_of_K K b]
  set ET : Divisor Fq K := ∑ P ∈ T, (Finsupp.single P (1 : ℤ) : Divisor Fq K) with hET
  have hETc : ∀ P : Place Fq K, ET.coeff P = if P ∈ T then 1 else 0 := by
    intro P
    show (∑ Q ∈ T, (Finsupp.single Q (1 : ℤ) : Divisor Fq K)) P = _
    rw [Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  have hle : GraphHeight.poleDiv (hFK K) (fun o : Option (Fin N) => o.elim 1 uK) ≤
      GraphHeight.poleDiv (hFK K) (fun o : Option (Fin n) => o.elim 1 b) + (ν : ℕ) • ET + Ctot := by
    intro P
    have e2 : (GraphHeight.poleDiv (hFK K) (fun o : Option (Fin n) => o.elim 1 b) + (ν : ℕ) • ET +
        Ctot).coeff P = (GraphHeight.poleDiv (hFK K) (fun o : Option (Fin n) => o.elim 1 b)).coeff P
          + (ν : ℤ) * ET.coeff P + Ctot.coeff P := by
      rw [← AlgebraicGeometry.WeilDivisor.coeff_nsmul, ← AlgebraicGeometry.WeilDivisor.coeff_add,
        ← AlgebraicGeometry.WeilDivisor.coeff_add]
    refine le_of_le_of_eq ?_ e2.symm
    show (GraphHeight.poleDiv (hFK K) (fun o : Option (Fin N) => o.elim 1 uK)).coeff P ≤ _
    rw [GraphHeight.poleDiv_apply, GraphHeight.poleDiv_apply, hETc]
    have hnn := hC0nn P
    set M : ℕ := Finset.univ.sup fun o : Option (Fin n) => (-(P.ord (o.elim 1 b))).toNat with hM
    have hET0 : (0 : ℤ) ≤ (ν : ℤ) * (if P ∈ T then 1 else 0) := by
      split_ifs <;> simp
    have hbsup : ∀ i : Fin n, (-(P.ord (b i))).toNat ≤ M := by
      intro i
      exact Finset.le_sup (f := fun o : Option (Fin n) => (-(P.ord (o.elim 1 b))).toNat)
        (Finset.mem_univ (some i))
    set R : ℤ := (M : ℤ) + (ν : ℤ) * (if P ∈ T then 1 else 0) + Ctot.coeff P with hR
    have hR0 : 0 ≤ R := by have := Int.natCast_nonneg M; omega
    have hsup : (Finset.univ.sup fun o : Option (Fin N) => (-(P.ord (o.elim 1 uK))).toNat) ≤
        R.toNat := by
      refine Finset.sup_le fun o _ => ?_
      refine Int.toNat_le_toNat ?_
      cases o with
      | none =>
        simp only [Option.elim, Place.ord_one]
        omega
      | some r =>
        simp only [Option.elim]
        set i := (finProdFinEquiv.symm r).1
        set a : ℕ := ((finProdFinEquiv.symm r).2 : ℕ)
        have ha : a ≤ ν := by have := (finProdFinEquiv.symm r).2.2; omega
        by_cases hx : b i = 0
        · have : uK r = 0 := by
            apply Subtype.ext
            show hasseKK K D a (b i) = 0
            rw [hx]; exact hasseKK_zero K D a
          rw [this, Place.ord_zero]
          omega
        by_cases hy : uK r = 0
        · rw [hy, Place.ord_zero]; omega
        have hh := hC0 a (b i) (uK r) hx hy rfl P
        rw [Divisor.coeff_poles, Divisor.coeff_poles] at hh
        simp only [Units.val_mk0] at hh
        have hcl := hCle a ha P
        have hbi := hbsup i
        have hTi : P.ord (b i) < 0 → P ∈ T := by
          intro h; by_contra hPT; exact absurd (hT P hPT i) (by omega)
        have hind : (if P.ord (b i) < 0 then (a : ℤ) else 0) ≤ (ν : ℤ) * (if P ∈ T then 1 else 0) := by
          by_cases h1 : P.ord (b i) < 0
          · rw [if_pos h1, if_pos (hTi h1)]
            have : (a : ℤ) ≤ ν := by exact_mod_cast ha
            omega
          · rw [if_neg h1]; exact hET0
        omega
    have := Int.ofNat_le.2 hsup
    rwa [Int.toNat_of_nonneg hR0] at this
  have hdeg := Divisor.degree_le_of_le hle
  rw [map_add, map_add, map_nsmul, nsmul_eq_mul, hET, degree_indicator] at hdeg
  have hdeg' : (Divisor.degree (GraphHeight.poleDiv (hFK K) (fun o : Option (Fin N) => o.elim 1 uK)) : ℝ) ≤
      Divisor.degree (GraphHeight.poleDiv (hFK K) (fun o : Option (Fin n) => o.elim 1 b)) +
        ν * ∑ P ∈ T, (P.degree : ℝ) + Divisor.degree Ctot := by
    have := hdeg
    exact_mod_cast this
  have hL : 0 ≤ Real.log (Fintype.card Fq) := Real.log_nonneg (one_lt_card Fq).le
  have hn : (0 : ℝ) < finrank (RatFunc Fq) K := by exact_mod_cast Module.finrank_pos
  have := mul_le_mul_of_nonneg_left hdeg' hL
  have h2 := div_le_div_of_nonneg_right this hn.le
  refine h2.trans (le_of_eq ?_)
  ring

end

end ZilberPinkCurves.HasseVar
