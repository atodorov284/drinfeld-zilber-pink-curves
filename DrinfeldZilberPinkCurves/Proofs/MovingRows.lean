module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkLowDim.Proofs.Sec9Intertwiner
public import DrinfeldZilberPinkLowDim.Proofs.Sec9RowsStable

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# `prop:moving`: the echelon rows intertwine, without the Frobenius norms in one block

Manuscript: release v0.1.0, proof of `prop:moving` ("Lemmas 9.8 and 9.9 and the proof of
Proposition 9.10 of [LD] do not use that the modules are finitely generated"). The proof of
[LD, Proposition 9.10] uses [LD, Lemma 9.3] (`lem:intertwiner`) for every pair of coordinates; that
lemma needs `H_Zywina = H_ZywinaOpen ∧ H_ZywinaNorm`. `prop:moving` assumes only `H_ZywinaOpen` and
`ℓ ≤ 1 ∨ H_ZywinaNorm` (MANUSCRIPT_ISSUES M4). Here:

* `intertwiner_same` (proved): for two coordinates of the same block, `H_ZywinaOpen` alone gives
  `R Φ_j = Φ_i R` for every `R ≠ 0` commuting with `ρ_λ(W'')`. Proof: the elements fixed by
  `c(y) = R y R^{-1}` form a division subring containing `ρ_λ(W'')`, and `H_ZywinaOpen` writes every
  integral `b ∈ 𝔇_λ` as `(ρ(σ_1) - 1)^{-1}(ρ(σ_b) - 1)` (the argument of `conj_frakD` in
  `ZilberPinkLowDim.Sec9Intertwiner`, adapted from images to fixed points); `Φ^{-1}` is integral.
* `intertwiner_moving` (proved): the conclusion for any pair `i, j` under `H_ZywinaOpen` and
  `λ(i) = λ(j) ∨ H_ZywinaNorm` (the cross-block case is `Sec9Intertwiner.intertwiner_proof`).
* `rho_nontrivial_open` (proved): `ZilberPinkLowDim.Sec9RowsStable.rho_nontrivial` from
  `H_ZywinaOpen` alone (its proof uses only that conjunct).
* `rows_stable_moving` (proved): `ZilberPinkLowDim.Sec9RowsStable.rows_stable_proof` with
  `H_ZywinaOpen` and `∀ i j, λ(i) = λ(j) ∨ H_ZywinaNorm` in place of `H_Zywina`.

Author: `arago-opus` (2026-12-30).
-/

universe u v w

namespace ZilberPinkCurves.MovingRows

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec9Draft ZilberPinkLowDim.Sec9Intertwiner
open scoped ENNReal

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb] [IsAlgClosed Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (p : ℕ) [Fact p.Prime] [CharP Kb p] (w : ℕ)

/-- **Same block** (adapted from `ZilberPinkLowDim.Sec9Intertwiner.conj_frakD`): an `R ≠ 0`
commuting with `ρ_λ(W'')` commutes with `Φ_λ`, by `H_ZywinaOpen` alone. -/
theorem intertwiner_same (hO : H_ZywinaOpen Fq Kb) (hq : Fintype.card Fq = p ^ w)
    (G : ProdModule Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (Zc : Fin G.cd.ℓ → ℤ → Kb) (hZc : ∀ lam, IsAdmissibleSeries (G.cd.ψ lam) K (Zc lam))
    (K'' : IntermediateField (RatFunc Fq) Kb) (hKK : K ≤ K'')
    (hK'' : FiniteDimensional (RatFunc Fq) K'')
    (F : Type u) [Field F] [Algebra Kb F] [CharP F p] [PerfectRing F p]
    (i j : Fin G.n) (hij : G.cd.cls i = G.cd.cls j) (R : LF p F) (hR : R ≠ 0)
    (hcomm : ∀ σ : Kb ≃ₐ[K''] Kb, IsWeilDeg Fq σ 0 →
      R * embedL p w F (rho p w (Zc (G.cd.cls j)) σ 0) =
        embedL p w F (rho p w (Zc (G.cd.cls i)) σ 0) * R) :
    R * embedL p w F (psiSkew p w (G.cd.ψ (G.cd.cls j)) Polynomial.X) =
      embedL p w F (psiSkew p w (G.cd.ψ (G.cd.cls i)) Polynomial.X) * R := by
  classical
  rw [hij] at hcomm ⊢
  obtain ⟨R', hRR', hR'R⟩ := skew_inv hR
  have hw := w_pos_of_card p w hq
  have hsj : (G.cd.ψ (G.cd.cls j)).s = 1 := by rw [← hG.2 j]; exact G.s_eq j
  set ψj := G.cd.ψ (G.cd.cls j) with hψj
  set emb := embRing (Kb' := Kb) p w F hw with hemb
  simp only [embedL_eq p w F hw] at hcomm ⊢
  -- the fixed points of `c(y) = R y R'`
  set P : Lk (Kb := Kb) p w → Prop := fun x => R * emb x * R' = emb x with hP
  have Pmul : ∀ x y, P x → P y → P (x * y) := by
    intro x y hx hy
    show R * emb (x * y) * R' = emb (x * y)
    have e : R * (emb x * emb y) * R' = (R * emb x * R') * (R * emb y * R') := by
      simp only [mul_assoc]; rw [← mul_assoc R' R, hR'R, one_mul]
    rw [map_mul, e, hx, hy]
  have Psub : ∀ x y, P x → P y → P (x - y) := by
    intro x y hx hy
    show R * emb (x - y) * R' = emb (x - y)
    rw [map_sub, mul_sub, sub_mul, hx, hy]
  have Pone : P 1 := by show R * emb 1 * R' = emb 1; rw [map_one, mul_one, hRR']
  have Ppow : ∀ x, P x → ∀ n : ℕ, P (x ^ n) := by
    intro x hx n
    induction n with
    | zero => rw [pow_zero]; exact Pone
    | succ n ih => rw [pow_succ]; exact Pmul _ _ ih hx
  have Pinv : ∀ x xi, P x → x * xi = 1 → xi * x = 1 → P xi := by
    intro x xi hx h1 h2
    show R * emb xi * R' = emb xi
    have e1 : R * emb xi * R' * emb x = 1 := by
      rw [← hx]
      calc R * emb xi * R' * (R * emb x * R') = R * (emb xi * emb x) * R' := by
            simp only [mul_assoc]; rw [← mul_assoc R' R, hR'R, one_mul]
        _ = 1 := by rw [← map_mul, h2, map_one, mul_one, hRR']
    calc R * emb xi * R' = R * emb xi * R' * (emb x * emb xi) := by
          rw [← map_mul, h1, map_one, mul_one]
      _ = emb xi := by rw [← mul_assoc, e1, one_mul]
  have Prho : ∀ σ : Kb ≃ₐ[K''] Kb, IsWeilDeg Fq σ 0 → P (rho p w (Zc (G.cd.cls j)) σ 0) := by
    intro σ hσ
    show R * emb _ * R' = emb _
    rw [hcomm σ hσ, mul_assoc, hRR', mul_one]
  -- integral elements of `𝔇`
  obtain ⟨PM, hPM⟩ := zywina_open_Lk p w hO hq ψj K hsj (hmax _) hK.1 (hK.2.1 _)
    (fun b hb => hK.2.2 _ b hb) (Zc (G.cd.cls j)) (hZc _) K'' hKK hK''
  have hzS0 := skewOf_adm_ne_zero p w (hZc (G.cd.cls j))
  obtain ⟨zI, z1, z2⟩ := skew_inv hzS0
  have hbρ : ∀ b ∈ frakD p w ψj, SkewLaurent.IsIntegral b →
      ∃ σ : Kb ≃ₐ[K''] Kb, IsWeilDeg Fq σ 0 ∧ b = PM * (rho p w (Zc (G.cd.cls j)) σ 0 - 1) := by
    intro b hb hbi
    obtain ⟨σ, hσ, heq⟩ := hPM b hb hbi
    refine ⟨σ, hσ, ?_⟩
    rw [rho_eq_mul p w _ σ zI z1 z2]
    calc b = b * skewOf (Zc (G.cd.cls j)) * zI := by rw [mul_assoc, z1, mul_one]
      _ = _ := by rw [heq, mul_assoc, sub_mul, z1]
  obtain ⟨σ0, hσ0, h0⟩ := hbρ 1 (Subring.one_mem _) (fun k hk => by
    rw [SkewLaurent.coeff_one]; exact if_neg hk.ne')
  set u := rho p w (Zc (G.cd.cls j)) σ0 0 - 1 with hu
  have hPM0 : PM ≠ 0 := by rintro rfl; rw [zero_mul] at h0; exact skew_one_ne_zero h0
  obtain ⟨PMi, c1, c2⟩ := skew_inv hPM0
  have huPM : u = PMi := by
    calc u = PMi * PM * u := by rw [c2, one_mul]
      _ = PMi := by rw [mul_assoc, ← h0, mul_one]
  have hPu : P u := Psub _ _ (Prho σ0 hσ0) Pone
  have hPPM : P PM := Pinv u PM hPu (by rw [huPM, c2]) (by rw [huPM, c1])
  have Pint : ∀ b ∈ frakD p w ψj, SkewLaurent.IsIntegral b → P b := by
    intro b hb hbi
    obtain ⟨σ, hσ, rfl⟩ := hbρ b hb hbi
    exact Pmul _ _ hPPM (Psub _ _ (Prho σ hσ) Pone)
  -- `Φ^{-1}` is integral, hence fixed, hence `Φ` is fixed
  set Φ' := addSkew (Kb := Kb) p w ψj.phiCoeffsG with hΦ'
  have hΦmem : Φ' ∈ frakD p w ψj := phi_mem_frakD p w hq ψj
  have hΦ0 : Φ' ≠ 0 := by
    intro h; have := phi_coeff_r p w ψj; rw [← hΦ', h] at this
    exact ψj.κ_top (by rw [← this]; rfl)
  obtain ⟨ΦI, d1, d2⟩ := skew_inv hΦ0
  have hΦImem : ΦI ∈ frakD p w ψj := mem_centralizer_of_inv hΦmem d1 d2
  have hΦIord : SkewLaurent.OrdGe ψj.r ΦI :=
    SkewLaurent.ordGe_of_mul_eq_one (by rw [phi_coeff_r]; exact ψj.κ_top) (phi_coeff_gt p w ψj) d1
  have hPΦI : P ΦI := Pint ΦI hΦImem (isIntegral_of_ordGe p w (hΦIord.mono (by positivity)))
  have hPΦ : P Φ' := Pinv ΦI Φ' hPΦI d2 d1
  rw [psiSkew_X]
  have h := hPΦ
  simp only [hP] at h
  calc R * emb Φ' = R * emb Φ' * R' * R := by rw [mul_assoc _ R', hR'R, mul_one]
    _ = emb Φ' * R := by rw [h]

/-- **The intertwining step of [LD, Prop 9.10]** for any pair of coordinates, under `H_ZywinaOpen`
and `λ(i) = λ(j) ∨ H_ZywinaNorm`. -/
theorem intertwiner_moving (hO : H_ZywinaOpen Fq Kb) (hq : Fintype.card Fq = p ^ w)
    (G : ProdModule Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (Zc : Fin G.cd.ℓ → ℤ → Kb) (hZc : ∀ lam, IsAdmissibleSeries (G.cd.ψ lam) K (Zc lam))
    (K'' : IntermediateField (RatFunc Fq) Kb) (hKK : K ≤ K'')
    (hK'' : FiniteDimensional (RatFunc Fq) K'')
    (F : Type v) [Field F] [Algebra Kb F] [CharP F p] [PerfectRing F p]
    (i j : Fin G.n) (hij : G.cd.cls i = G.cd.cls j ∨ H_ZywinaNorm Fq Kb) (R : LF p F) (hR : R ≠ 0)
    (hcomm : ∀ σ : Kb ≃ₐ[K''] Kb, IsWeilDeg Fq σ 0 →
      R * embedL p w F (rho p w (Zc (G.cd.cls j)) σ 0) =
        embedL p w F (rho p w (Zc (G.cd.cls i)) σ 0) * R) :
    R * embedL p w F (psiSkew p w (G.cd.ψ (G.cd.cls j)) Polynomial.X) =
      embedL p w F (psiSkew p w (G.cd.ψ (G.cd.cls i)) Polynomial.X) * R := by
  rcases hij with hij | hN
  · exact intertwiner_same p w hO hq G hG hmax K hK Zc hZc K'' hKK hK'' F i j hij R hR hcomm
  · exact (intertwiner_proof p w ⟨hO, hN⟩ hq G hG hmax K hK Zc hZc K'' hKK hK'' F i j R hR
      hcomm).2

open ZilberPinkLowDim.Sec9RowsStable in
/-- `ZilberPinkLowDim.Sec9RowsStable.rho_nontrivial` from `H_ZywinaOpen` alone. -/
theorem rho_nontrivial_open (hO : H_ZywinaOpen Fq Kb) (hq : Fintype.card Fq = p ^ w)
    (G : ProdModule Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K) (lam : Fin G.cd.ℓ)
    (Z : ℤ → Kb) (hZa : IsAdmissibleSeries (G.cd.ψ lam) K Z)
    (K'' : IntermediateField (RatFunc Fq) Kb) (hKK : K ≤ K'')
    (hK'' : FiniteDimensional (RatFunc Fq) K'') :
    ∃ σ : Kb ≃ₐ[K''] Kb, IsWeilDeg Fq σ 0 ∧ rho p w Z σ 0 ≠ 1 := by
  obtain ⟨m, hm⟩ := hO (G.cd.ψ lam) K (G.cd.ψ_s lam) (hmax lam) hK.1 (hK.2.1 lam) (hK.2.2 lam)
    Z hZa K'' hKK hK''
  obtain ⟨σ, hσfix, hσ⟩ := hm (twTauPow 0)
    ⟨0, fun k hk => by by_contra h; exact hk (by simp [twTauPow]; omega)⟩
    (fun k hk => by simp [twTauPow]; omega)
    (fun e _ => by rw [twMul_one_left, twMul_one_right p w hq])
  refine ⟨σ, fun x hx => by rw [hσfix x hx, twistPow_zero], fun h1 => ?_⟩
  have hZs : (skewOf Z : Lk (Kb := Kb) p w).coeff = Z := skewOf_coeff_of_bdd Z hZa.1
  have hσZs : (skewOf (fun k => σ (Z k)) : Lk (Kb := Kb) p w).coeff = fun k => σ (Z k) :=
    skewOf_coeff_of_bdd _ fun k hk => by rw [hZa.1 k hk, map_zero]
  have hne : (skewOf Z : Lk (Kb := Kb) p w) ≠ 0 := fun h => hZa.2.1 (by
    rw [← hZs, h]; rfl)
  unfold rho at h1
  rw [SkewLaurent.single_zero_one, mul_one, Ring.inverse_eq_inv', mul_inv_eq_one₀ hne] at h1
  have hfix : ∀ k, σ (Z k) = Z k := fun k => by
    have := congrArg (fun f : Lk (Kb := Kb) p w => f.coeff k) h1
    simp only [hσZs, hZs] at this
    exact this
  rw [twMul_one_left] at hσ
  have hz : (fun k => σ (Z k) - Z k) = fun _ => (0 : Kb) := funext fun k => by rw [hfix, sub_self]
  rw [hz, twMul_zero_right] at hσ
  exact hZa.2.1 (congrFun hσ 0)

open ZilberPinkLowDim.Sec9RowsStable in
/-- **`rows_stable` for `prop:moving`**: `ZilberPinkLowDim.Sec9RowsStable.rows_stable_proof` with
`H_ZywinaOpen` and `λ(i) = λ(j) ∨ H_ZywinaNorm` for all `i, j` in place of `H_Zywina`. -/
theorem rows_stable_moving (U : Ultrafilter ℕ) (M : ℕ → ℝ) (hO : H_ZywinaOpen Fq Kb)
    (G : ProdModule Fq Kb) (hcross : ∀ i j : Fin G.n, G.cd.cls i = G.cd.cls j ∨ H_ZywinaNorm Fq Kb)
    (hq : Fintype.card Fq = p ^ w) (hU : UltraSetting U M)
    (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (Zc : Fin G.cd.ℓ → ℤ → Kb) (hZc : ∀ lam, IsAdmissibleSeries (G.cd.ψ lam) K (Zc lam))
    (K'' : IntermediateField (RatFunc Fq) Kb) (hKK : K ≤ K'')
    (hK'' : FiniteDimensional (RatFunc Fq) K'')
    (x : Fin G.n → Kst (Kb := Kb) U) (hxh : ∀ j, hgt (Fq := Fq) U M (x j) < ⊤)
    (Q : Fin G.n → LL p U (Kb := Kb)) (hQp : ∀ j, (Q j).IsPoly)
    (hQ0 : ∀ j k, (Q j).coeff k ∈ F0 (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U) (hQ : Q ≠ 0)
    (hQσ : ∀ σ : Kb ≃ₐ[K''] Kb, IsWeilDeg Fq σ 0 →
      IsZeroInCompletion (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U
        (fun j => Q j * (embedL p w (Kst (Kb := Kb) U) (rho p w (Zc (G.cd.cls j)) σ 0) - 1)) x) :
    ∀ m : ℕ, IsZeroInCompletion (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U
      (fun j => Q j * embedL p w (Kst (Kb := Kb) U) (psiSkew p w (G.cd.ψ (G.cd.cls j))
        Polynomial.X) ^ m) x := by
  have hw : 0 < w := w_pos_of_card p w hq
  set S := L0 Fq (Kb := Kb) p U M hU
  set E := embedL (Kb := Kb) p w (Kst (Kb := Kb) U)
  refine RowSpan.good_pow (S := S) (L0_inv p U M hU)
    (fun σ : Kb ≃ₐ[K''] Kb => IsWeilDeg Fq σ 0)
    (fun j σ => E (rho p w (Zc (G.cd.cls j)) σ 0))
    (fun j => E (psiSkew p w (G.cd.ψ (G.cd.cls j)) Polynomial.X)) Q
    (fun j => (mem_L0 p U M hU _).2 (hQ0 j))
    (fun j σ _ => embedL_mem_L0 p w U M hU _)
    (fun j => embedL_mem_L0 p w U M hU _)
    ?_ ?_ ?_
    (fun R => IsZeroInCompletion (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U R x)
    (isZero_zero p U M x)
    (fun u v _ _ hu hv => isZero_add p U M hU u v x hu hv)
    (fun c hc v hv hgv => isZero_smul p U M hU c hc v hv x hxh hgv)
    hQσ
  · intro σ η hσ hη
    refine ⟨σ * η, isWeilDeg_mul σ η hσ hη, fun j => ?_⟩
    simp only [E]
    rw [ZilberPinkLowDim.Sec9RowsStable.rho_mul p w hq G hG K hK _ _ (hZc _) K'' hKK σ η hσ hη,
      embedL_mul p w U hw]
  · intro j
    obtain ⟨σ, hσ, hne⟩ := rho_nontrivial_open p w hO hq G hG hmax K hK (G.cd.cls j) _ (hZc _) K''
      hKK hK''
    refine ⟨σ, hσ, fun h => hne (embedL_injective p w U hw ?_)⟩
    rw [embedL_one p w U hw]
    exact h
  · intro i j R hR hcomm
    exact intertwiner_moving p w hO hq G hG hmax K hK Zc hZc K'' hKK hK'' (Kst (Kb := Kb) U) i j
      (hcross i j) R hR hcomm

end

end ZilberPinkCurves.MovingRows
