module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkLowDim.Proofs.OneTuple

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false

/-!
# Siu's inequality on a surface: the height inequality used by `prop:rigid`

Adapted from `ZilberPinkLowDim.SiuHyp.isBigGraph_of_H_Siu` (`Infra/SiuHyp.lean`) and
`ZilberPinkLowDim.Sec5OneTupleProof.onetuple_of_H_Siu` (`Proofs/OneTuple.lean`): the same proofs,
for an arbitrary family of polynomials with total degree bounds (instead of rows of a product), on a
surface `C' × C'` and functions of `v' - v`, from `H_Siu2` (exactly this instance).
-/

universe u v w

namespace ZilberPinkCurves.RigidSiu

open DenisAxSchanuel WeakZilberPink ZilberPink ZilberPinkLowDim ZilberPinkLowDim.Sec5
  ZilberPinkLowDim.SiuHyp ZilberPinkLowDim.Sec5OneTupleProof

noncomputable section

variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb]

/-- Adapted from `SiuHyp.isBigGraph_of_H_Siu`, for surfaces and `H_Siu2`. -/
theorem isBigGraph_of_H_Siu2 (hH : H_Siu2 Kb) {n : ℕ} (C' : Set (Fin n → Kb))
    (X : Set (Fin (n + n) → Kb)) (hXC : X = siuProdSet C')
    [Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime] (hX : IsIrred X) (hv : vdim X = 2)
    (g : Fin (vdim X) → MvPolynomial (Fin n) Kb)
    (f : Fin (vdim X) → MvPolynomial (Fin (n + n)) Kb)
    (hfg : ∀ j, f j = MvPolynomial.bind₁ (siuDiffSubst n) (g j)) (ε : ℚ) (hε : 0 < ε)
    (hsiu : (ε : ℝ) * ∑ j, ((interPH X f {j}ᶜ).toNat : ℝ) < genDeg X f) :
    IsBigGraph X (fun j => toFun X (f j)) ε.den
      (fun k v => (k : ℤ) * ∑ j, (ordP v (toFun X (f j)) : ℤ) -
        ((k / ε.den : ℕ) : ℤ) * ε.num * (ordH X v : ℤ)) := by
  have hd : 1 ≤ vdim X := by omega
  set a : ℕ := ε.den with ha
  set b : ℕ := ε.num.toNat with hbdef
  set I : ℝ := ∑ j, ((interPH X f {j}ᶜ).toNat : ℝ) with hI
  set Δ : ℝ := (genDeg X f : ℝ) with hΔ
  have hnum : 0 < ε.num := Rat.num_pos.2 hε
  have hb : (b : ℤ) = ε.num := Int.toNat_of_nonneg hnum.le
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ε.den_pos
  have hεab : (ε : ℝ) = b / a := by
    rw [Rat.cast_def]
    congr 1
    exact_mod_cast hb.symm
  set V : ℝ := (a : ℝ) ^ vdim X * Δ - (a : ℝ) ^ (vdim X - 1) * b * I with hV
  have hVpos : 0 < V := by
    have hpow : (a : ℝ) ^ vdim X = (a : ℝ) ^ (vdim X - 1) * a := by
      rw [← pow_succ, Nat.sub_add_cancel hd]
    have h1 : V = (a : ℝ) ^ (vdim X - 1) * (a * (Δ - (ε : ℝ) * I)) := by
      rw [hV, hpow, hεab]
      field_simp
    rw [h1]
    have : 0 < Δ - (ε : ℝ) * I := by linarith
    positivity
  obtain ⟨M, hM⟩ := hH n C' X hXC hX hv g f hfg (SiuHyp.interPH_ne_top X hX f) a b ε.den_pos (V / 2) (by positivity)
  refine ⟨V / 2 / (a : ℝ) ^ vdim X, by positivity, M, fun k hk => ?_⟩
  have hm := hM k hk
  have hc : ((a : ℝ) ^ vdim X * (genDeg X f : ℝ) - (a : ℝ) ^ (vdim X - 1) * b *
      ∑ j, ((interPH X f {j}ᶜ).toNat : ℝ) - V / 2) = V / 2 := by
    rw [hV, hΔ, hI]; ring
  rw [hc] at hm
  have heq : (fun v : AddValuation (funField X) (WithTop ℤ) =>
      ((k * a : ℕ) : ℤ) * ∑ j, (ordP v (toFun X (f j)) : ℤ) -
        (((k * a) / a : ℕ) : ℤ) * ε.num * (ordH X v : ℤ)) =
      fun v => (k : ℤ) * ((a : ℤ) * ∑ j, (ordP v (toFun X (f j)) : ℤ) -
        (b : ℤ) * (ordH X v : ℤ)) := by
    funext v
    have hdiv : (k * a) / a = k := Nat.mul_div_cancel _ ε.den_pos
    rw [hdiv, ← hb]
    push_cast
    ring
  simp only []
  rw [heq]
  refine le_trans (le_of_eq ?_) hm
  have hane : (a : ℝ) ^ vdim X ≠ 0 := pow_ne_zero _ ha0.ne'
  push_cast
  rw [mul_pow]
  field_simp


variable {Fq : Type w} [Field Fq] [Fintype Fq] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- **Height inequality on a surface** (adapted from `Sec5OneTupleProof.onetuple_of_H_Siu`) for
polynomials `f_j` with `deg f_j ≤ w_j`, from the instance of `H_Siu2` at `(X, f)`. -/
theorem surface_height_ineq (hH : H_Siu2 Kb) {n : ℕ} (C' : Set (Fin n → Kb))
    (X : Set (Fin (n + n) → Kb)) (hXC : X = siuProdSet C')
    (hX : IsIrred X) (hv : vdim X = 2) (G : Fin (vdim X) → MvPolynomial (Fin n) Kb)
    (F : Fin (vdim X) → MvPolynomial (Fin (n + n)) Kb)
    (hFG : ∀ j, F j = MvPolynomial.bind₁ (siuDiffSubst n) (G j))
    (wt : Fin (vdim X) → ℕ) (hwt : ∀ j, (F j).totalDegree ≤ wt j) (hwt1 : ∀ j, 1 ≤ wt j)
    (hΔ : 0 < genDeg X F) :
    ∃ Z : Set (Fin (n + n) → Kb), IsZarClosed Z ∧ ¬ X ⊆ Z ∧ ∃ c : ℝ, ∀ y ∈ X \ Z,
      (genDeg X F : ℝ) /
          (2 * ((DenisAxSchanuel.Var.degIrr X).toNat : ℝ) *
            ∑ j, ∏ i ∈ Finset.univ.erase j, (wt i : ℝ)) *
          projHeight Fq y - c ≤
        ∑ j, ZilberPink.Infra.FFHeight.stdHeight Fq Kb (MvPolynomial.eval y (F j)) := by
  have : Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime := ⟨hX.2⟩
  have hd : 1 ≤ vdim X := by omega
  set Δ : ℕ := genDeg X F with hΔdef
  set δ : ℕ := (DenisAxSchanuel.Var.degIrr X).toNat with hδ
  set W : ℕ := ∑ j, ∏ i ∈ Finset.univ.erase j, wt i with hW
  have hWcast : (W : ℝ) = ∑ j, ∏ i ∈ Finset.univ.erase j, (wt i : ℝ) := by
    simp [hW]
  rw [← hWcast]
  by_cases hδ0 : δ = 0
  · -- degenerate case: `-c ≤ ∑ h`
    obtain ⟨Z, hZ, hXZ, c, hc⟩ := height_le_of_graph_section (Fq := Fq) X hX F 1 0 le_rfl 1
      one_ne_zero (fun v _ => by
        rw [AddValuation.map_one]
        have : (0 : ℤ) ≤ (1 : ℤ) * ∑ j, (ordP v (toFun X (F j)) : ℤ) - (0 : ℤ) * ordH X v := by
          simp only [one_mul, zero_mul, sub_zero]
          exact Finset.sum_nonneg fun j _ => by positivity
        exact WithTop.coe_le_coe.2 (by omega))
    refine ⟨Z, hZ, hXZ, c, fun y hy => ?_⟩
    have := hc y hy
    simp only [Nat.cast_zero, zero_mul, zero_sub, Nat.cast_one, one_mul] at this
    rw [hδ0]
    simpa using this
  · have hW1 : 1 ≤ W := by
      have hj : (⟨0, hd⟩ : Fin (vdim X)) ∈ Finset.univ := Finset.mem_univ _
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj)
      exact Finset.one_le_prod fun i _ => hwt1 i
    have hδfin : DenisAxSchanuel.Var.degIrr X = (δ : ℕ∞) := by
      rw [hδ]
      refine (ENat.natCast_toNat ?_).symm
      intro htop
      exact hδ0 (by rw [hδ, htop]; rfl)
    set ε : ℚ := (Δ : ℚ) / (2 * δ * W) with hε
    have hδpos : (0 : ℚ) < δ := by exact_mod_cast Nat.pos_of_ne_zero hδ0
    have hWpos : (0 : ℚ) < W := by exact_mod_cast hW1
    have hΔpos : (0 : ℚ) < Δ := by exact_mod_cast hΔ
    have hεpos : 0 < ε := by rw [hε]; positivity
    -- the product bound of `lem:polar`
    have hbound : ∀ j, (interPH X F {j}ᶜ).toNat ≤ δ * ∏ i ∈ Finset.univ.erase j,
        wt i := by
      intro j
      have h := Sec5PolarProof.interPH_le_of_totalDegree X hX rfl F
        wt hwt
        (Finset.univ.erase j)
      rw [← compl_singleton_eq_coe_erase, hδfin] at h
      have h' : interPH X F {j}ᶜ ≤ ((δ * ∏ i ∈ Finset.univ.erase j,
          wt i : ℕ) : ℕ∞) := by
        push_cast; exact h
      exact (ENat.toNat_le_of_le_natCast h')
    have hsiu : (ε : ℝ) * ∑ j, ((interPH X F {j}ᶜ).toNat : ℝ) < (Δ : ℝ) := by
      have h1 : ∑ j, ((interPH X F {j}ᶜ).toNat : ℝ) ≤ (δ : ℝ) * W := by
        rw [hW]; push_cast; rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ => by exact_mod_cast hbound j
      have h2 : (ε : ℝ) * ((δ : ℝ) * W) = (Δ : ℝ) / 2 := by
        rw [hε]; push_cast
        field_simp
      have hεr : (0 : ℝ) ≤ ε := by exact_mod_cast hεpos.le
      have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ
      calc (ε : ℝ) * ∑ j, ((interPH X F {j}ᶜ).toNat : ℝ) ≤ (ε : ℝ) * ((δ : ℝ) * W) :=
            mul_le_mul_of_nonneg_left h1 hεr
        _ = (Δ : ℝ) / 2 := h2
        _ < Δ := by linarith
    have hbig := isBigGraph_of_H_Siu2 hH C' X hXC hX hv G F hFG ε hεpos hsiu
    obtain ⟨t, ht1, φ, hφ, hsec⟩ := exists_section_of_isBigGraph X _ ε.den ε.den_pos _ hbig
    have hm0 : 1 ≤ t * ε.den := Nat.mul_pos (by omega) ε.den_pos
    have hnum : 0 < ε.num := Rat.num_pos.2 hεpos
    obtain ⟨Z, hZ, hXZ, c, hc⟩ := height_le_of_graph_section (Fq := Fq) X hX F (t * ε.den)
      (t * ε.num.toNat) hm0 φ hφ (fun v hv => by
        have := hsec v hv
        rw [Nat.mul_div_cancel _ ε.den_pos] at this
        convert this using 3
        push_cast
        rw [Int.toNat_of_nonneg hnum.le])
    have hden : (0 : ℝ) < ((t * ε.den : ℕ) : ℝ) := by exact_mod_cast hm0
    refine ⟨Z, hZ, hXZ, c / ((t * ε.den : ℕ) : ℝ), fun y hy => ?_⟩
    have h := hc y hy
    have hεreal : (ε : ℝ) = (Δ : ℝ) / (2 * δ * W) := by rw [hε]; push_cast; ring
    have hεnd : (ε : ℝ) = ((t * ε.num.toNat : ℕ) : ℝ) / ((t * ε.den : ℕ) : ℝ) := by
      have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
      have hz : ((ε.num.toNat : ℕ) : ℤ) = ε.num := Int.toNat_of_nonneg hnum.le
      have hc' : ((ε.num.toNat : ℕ) : ℝ) = (ε.num : ℝ) := by exact_mod_cast hz
      rw [Rat.cast_def]
      push_cast
      rw [hc', mul_div_mul_left _ _ ht0]
    rw [← hεreal, hεnd]
    rw [div_mul_eq_mul_div, ← sub_div, div_le_iff₀ hden]
    linarith

end

end ZilberPinkCurves.RigidSiu
