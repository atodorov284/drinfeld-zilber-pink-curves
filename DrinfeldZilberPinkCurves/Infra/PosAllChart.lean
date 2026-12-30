module

public import DrinfeldZilberPinkCurves.Infra.LogChartExists

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# A chart with a logarithm off a hypersurface (leaf P-POSALL, `cor:posall`)

`exists_logChart_avoid`: for `X` irreducible of dimension `d ≥ 1` and `g ∉ I(X)`, a `LogChart` of
`X` on whose whole closed unit polydisc `g ∘ e_{G'} ∘ L` does not vanish. This is the chart of the
proof of `cor:posall` ("a small polydisc in the smooth locus of `X` off `X^{an,s}`").

Adapted from `ZilberPinkCurves.LogChart.exists_algParam` (`Infra/LogChartAlg.lean`),
`ZilberPinkCurves.LogChart.exists_anParam` (`Infra/LogChartAnalytic.lean`) and
`ZilberPinkCurves.exists_logChart` (`Infra/LogChartExists.lean`) (LOGCHART, krasner-opus):
* `exists_algParam_avoid`: the point `v` of the hypersurface model is chosen with `g(v) ≠ 0` as
  well, and the model returns `v` itself at `(y₀, t₀)` (`R_j(y₀, t₀) = v_j D(y₀)`);
* `exists_anParam_avoid`: the parametrization `x` has `g(x(0)) ≠ 0`, hence `g(x(z)) ≠ 0` on a
  small polydisc (continuity, `Rigid.evalPS_subst`);
* `exists_logChart_avoid`: the rescaling `ε` is also chosen below that radius.
-/

universe u v w

namespace ZilberPinkCurves.LogChart

open MvPolynomial

/-- **Hypersurface model at a point off `g = 0`** (adapted from
`ZilberPinkCurves.LogChart.exists_algParam` (`Infra/LogChartAlg.lean`): the point `v` is also chosen
with `g(v) ≠ 0`, and `x = R(y₀, t₀) / D(y₀)` is this point `v`). -/
theorem exists_algParam_avoid {Kb : Type v} [Field Kb] [IsAlgClosed Kb] {N : ℕ}
    (V : Set (Fin N → Kb)) (hV : WeakZilberPink.IsIrred V) (d : ℕ)
    (hd : ZilberPinkLowDim.Sec5.vdim V = d) (gA : MvPolynomial (Fin N) Kb)
    (hgA : gA ∉ vanishingIdeal Kb V) :
    ∃ (ι : Fin d → Fin N) (P D : MvPolynomial (Option (Fin d)) Kb)
      (R : Fin N → MvPolynomial (Option (Fin d)) Kb) (y₀ : Fin d → Kb) (t₀ : Kb),
      (∀ k, R (ι k) = X (some k) * D) ∧
      eval (fun o => Option.elim o t₀ y₀) P = 0 ∧
      eval (fun o => Option.elim o t₀ y₀) (pderiv none P) ≠ 0 ∧
      eval (fun o => Option.elim o t₀ y₀) D ≠ 0 ∧
      eval (fun j => eval (fun o => Option.elim o t₀ y₀) (R j) /
        eval (fun o => Option.elim o t₀ y₀) D) gA ≠ 0 ∧
      ∀ (S : Type u) [CommRing S] [IsDomain S] [Algebra Kb S] (y : Fin d → S) (t w : S),
        (∀ c : MvPolynomial (Fin d) Kb, c ≠ 0 → aeval y c ≠ 0) →
        aeval (fun o => Option.elim o t y) P = 0 →
        aeval (fun o => Option.elim o t y) D * w = 1 →
        ∀ f ∈ vanishingIdeal Kb V,
          aeval (fun j => aeval (fun o => Option.elim o t y) (R j) * w) f = 0 := by
  classical
  haveI : Fact (vanishingIdeal Kb V).IsPrime := ⟨hV.2⟩
  obtain ⟨ι, θ, hind, hθint, hθtop, hsep⟩ := exists_fieldData V hV d hd
  set F := ZilberPinkLowDim.GenDegBezout.Lg V fun k => X (ι k) with hF
  set c : Fin N → ZilberPinkLowDim.Sec5.funField V :=
    fun j => ZilberPinkLowDim.Sec5.toFun V (X j) with hc
  set y : Fin d → ZilberPinkLowDim.Sec5.funField V := fun k => c (ι k) with hy
  set μ := minpoly F θ with hμ
  set n := μ.natDegree + 1 with hn
  have hxpoly : ∀ j, ∃ g : Polynomial F, Polynomial.aeval θ g = c j := by
    intro j
    have hmem : c j ∈ IntermediateField.adjoin F {θ} := by rw [hθtop]; trivial
    rw [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hθint.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨g, hg⟩ := hmem
    exact ⟨g, hg⟩
  choose g hg using hxpoly
  set M := Finset.univ.sup (fun j => (g j).natDegree) + 1 with hM
  obtain ⟨δ, hδ0, hδ⟩ := exists_common_den hind (Finset.range n) (fun m => μ.coeff m)
  choose! pμ hpμ using hδ
  obtain ⟨D0, hD00, hD0⟩ := exists_common_den hind (Finset.univ ×ˢ Finset.range M)
    (fun jm : Fin N × ℕ => (g jm.1).coeff jm.2)
  choose! r hr using hD0
  set P : MvPolynomial (Option (Fin d)) Kb :=
    ∑ m ∈ Finset.range n, X none ^ m * rename some (pμ m) with hP
  set D : MvPolynomial (Option (Fin d)) Kb := rename some D0 with hD
  set Rg : Fin N → MvPolynomial (Option (Fin d)) Kb :=
    fun j => ∑ m ∈ Finset.range M, X none ^ m * rename some (r (j, m)) with hRg
  have hιinj : Function.Injective ι := by
    intro k k' h
    exact hind.injective (show y k = y k' by simp only [hy, h])
  set R : Fin N → MvPolynomial (Option (Fin d)) Kb :=
    fun j => if h : ∃ k, ι k = j then X (some h.choose) * D else Rg j with hR
  have hRι : ∀ k, R (ι k) = X (some k) * D := by
    intro k
    have hex : ∃ k', ι k' = ι k := ⟨k, rfl⟩
    simp only [hR, dif_pos hex]
    rw [hιinj hex.choose_spec]
  set Φ := aeval (R := Kb) (fun o => Option.elim o θ y) with hΦ
  have hΦP : Φ P = 0 := by
    rw [hP, aeval_sum_tpow]
    have h1 : ∑ m ∈ Finset.range n, θ ^ m * aeval y (pμ m) =
        aeval y δ * Polynomial.aeval θ μ := by
      rw [aeval_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [← hpμ m hm]
      simp only [IntermediateField.algebraMap_apply]
      ring
    simp only [Option.elim] at h1 ⊢
    rw [h1, hμ, minpoly.aeval, mul_zero]
  have hΦdP : Φ (pderiv none P) ≠ 0 := by
    rw [hP, aeval_pderiv_sum]
    have h1 : ∑ m ∈ Finset.range n, (m : ZilberPinkLowDim.Sec5.funField V) * θ ^ (m - 1) *
        aeval y (pμ m) = aeval y δ * Polynomial.aeval θ (Polynomial.derivative μ) := by
      rw [aeval_derivative_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [← hpμ m hm]
      simp only [IntermediateField.algebraMap_apply]
      ring
    simp only [Option.elim] at h1 ⊢
    rw [h1]
    refine mul_ne_zero ?_ ?_
    · intro h0
      exact hδ0 ((algebraicIndependent_iff_injective_aeval.mp hind) (by rw [h0, map_zero]))
    · exact hsep.aeval_derivative_ne_zero (minpoly.aeval F θ)
  have hΦD : Φ D = aeval y D0 := by
    rw [hD, hΦ, aeval_rename]; rfl
  have hyD0 : aeval y D0 ≠ 0 := fun h0 =>
    hD00 ((algebraicIndependent_iff_injective_aeval.mp hind) (by rw [h0, map_zero]))
  have hΦR : ∀ j, Φ (R j) = c j * Φ D := by
    intro j
    by_cases hj : ∃ k, ι k = j
    · obtain ⟨k, rfl⟩ := hj
      rw [hRι k, map_mul, hΦ, aeval_X]
      rfl
    · simp only [hR, dif_neg hj, hRg]
      rw [aeval_sum_tpow, hΦD, ← hg j, Polynomial.aeval_eq_sum_range' (n := M), Finset.sum_mul]
      · refine Finset.sum_congr rfl fun m hm => ?_
        have h1 := hr (j, m) (Finset.mem_product.mpr ⟨Finset.mem_univ _, hm⟩)
        simp only [Option.elim, Algebra.smul_def, IntermediateField.algebraMap_apply]
        change θ ^ m * aeval y (r (j, m)) = _
        rw [← h1]
        ring
      · rw [hM, Nat.lt_add_one_iff]
        exact Finset.le_sup (f := fun j => (g j).natDegree) (Finset.mem_univ j)
  -- the point
  have hcq : ∀ q : MvPolynomial (Fin N) Kb, ZilberPinkLowDim.Sec5.toFun V q = aeval c q :=
    fun q => ZilberPinkCurves.FibreDegree.toFun_eq_aeval V q
  obtain ⟨a, b, hb, hθab⟩ := IsFractionRing.div_surjective
    (A := ZilberPinkLowDim.Sec5.coordRing V) θ
  obtain ⟨qa, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨qb, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hθq : θ = aeval c qa / aeval c qb := by
    rw [← hθab, ← hcq, ← hcq]; rfl
  have hqb : aeval c qb ≠ 0 := by
    rw [← hcq]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hΦθ : (fun o => Option.elim o θ y) =
      (fun o => Option.elim o (aeval c qa / aeval c qb) (fun k => c (ι k))) := by
    rw [hθq]
  obtain ⟨H1, m1, hH1, hH1v⟩ := exists_hom c ι qa qb hqb P
  obtain ⟨H2, m2, hH2, hH2v⟩ := exists_hom c ι qa qb hqb (pderiv none P)
  have hH1I : H1 ∈ vanishingIdeal Kb V := by
    rw [← toFun_eq_zero_iff', hcq, hH1, ← hΦθ, ← hΦ, hΦP, zero_mul]
  have hD0c : aeval c (rename ι D0) = aeval y D0 := by rw [aeval_rename]; rfl
  have hg0 : aeval c gA ≠ 0 := by
    rw [← hcq]; exact fun h => hgA ((toFun_eq_zero_iff' V gA).mp h)
  have hGI : H2 * qb * rename ι D0 * gA ∉ vanishingIdeal Kb V := by
    rw [← toFun_eq_zero_iff', hcq, map_mul, map_mul, map_mul, hH2, ← hΦθ, ← hΦ, hD0c]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hΦdP (pow_ne_zero _ hqb)) hqb)
      hyD0) hg0
  obtain ⟨v, hvV, hv⟩ : ∃ v ∈ V, eval v (H2 * qb * rename ι D0 * gA) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hGI (mem_vanishingIdeal_iff.mpr fun x hx => by
      exact hcon x hx)
  rw [map_mul] at hv
  have hvg : eval v gA ≠ 0 := right_ne_zero_of_mul hv
  replace hv := left_ne_zero_of_mul hv
  rw [map_mul, map_mul] at hv
  -- the model returns `v` at `(y₀, t₀)`
  have hRv : ∀ j, eval (fun o => Option.elim o (eval v qa / eval v qb) (fun k => v (ι k))) (R j) =
      v j * eval (fun o => Option.elim o (eval v qa / eval v qb) (fun k => v (ι k))) D := by
    intro j
    obtain ⟨HR, mR, hHR, hHRv⟩ := exists_hom c ι qa qb hqb (R j)
    obtain ⟨HD, mD, hHD, hHDv⟩ := exists_hom c ι qa qb hqb D
    have hQ : HR * qb ^ mD - X j * HD * qb ^ mR ∈ vanishingIdeal Kb V := by
      rw [← toFun_eq_zero_iff', hcq]
      simp only [map_sub, map_mul, map_pow, aeval_X]
      rw [hHR, hHD, ← hΦθ, ← hΦ, hΦR j]
      ring
    have h0 : eval v (HR * qb ^ mD - X j * HD * qb ^ mR) = 0 := mem_vanishingIdeal_iff.mp hQ v hvV
    have hvqb' : eval v qb ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hv)
    simp only [map_sub, map_mul, map_pow, eval_X, hHRv v hvqb', hHDv v hvqb'] at h0
    have hne : eval v qb ^ (mR + mD) ≠ 0 := pow_ne_zero _ hvqb'
    apply mul_right_cancel₀ hne
    rw [pow_add]
    linear_combination h0
  have hvqb : eval v qb ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hv)
  have hvH2 : eval v H2 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hv)
  have hvD : eval v (rename ι D0) ≠ 0 := right_ne_zero_of_mul hv
  have hvD' : eval (fun o => Option.elim o (eval v qa / eval v qb) (fun k => v (ι k))) D ≠ 0 := by
    rw [hD, eval_rename]
    rw [eval_rename] at hvD
    exact hvD
  refine ⟨ι, P, D, R, fun k => v (ι k), eval v qa / eval v qb, hRι, ?_, ?_, hvD', ?_, ?_⟩
  · have h0 : eval v H1 = 0 := by
      exact mem_vanishingIdeal_iff.mp hH1I v hvV
    rw [hH1v v hvqb] at h0
    exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero _ hvqb)
  · intro h0
    rw [hH2v v hvqb, h0, zero_mul] at hvH2
    exact hvH2 rfl
  · have hfun : (fun j => eval (fun o => Option.elim o (eval v qa / eval v qb) (fun k => v (ι k)))
        (R j) / eval (fun o => Option.elim o (eval v qa / eval v qb) (fun k => v (ι k))) D) = v := by
      funext j
      rw [hRv j, mul_div_assoc, div_self hvD', mul_one]
    rw [hfun]
    exact hvg
  -- the substitution property
  intro S _ _ _ ys ts ws hindS hPS hDw f hf
  have hSL : Function.Injective (algebraMap S (FractionRing S)) := IsFractionRing.injective S _
  have hysinj : Function.Injective (aeval (R := Kb) ys) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    exact hindS p hp0 hp
  let σ0 : MvPolynomial (Fin d) Kb →ₐ[Kb] FractionRing S :=
    (IsScalarTower.toAlgHom Kb S (FractionRing S)).comp (aeval ys)
  have hσ0 : Function.Injective σ0 := hSL.comp hysinj
  let σ : F →ₐ[Kb] FractionRing S :=
    (IsFractionRing.liftAlgHom (K := FractionRing (MvPolynomial (Fin d) Kb)) hσ0).comp
      hind.aevalEquivField.symm.toAlgHom
  have hσpoly : ∀ (z : F) (p : MvPolynomial (Fin d) Kb), (z : ZilberPinkLowDim.Sec5.funField V) = aeval y p →
      σ z = σ0 p := by
    intro z p hz
    have h1 : hind.aevalEquivField.symm z = algebraMap _ _ p := by
      apply hind.aevalEquivField.injective
      apply Subtype.ext
      rw [AlgEquiv.apply_symm_apply, hind.aevalEquivField_algebraMap_apply_coe, hz]
    change IsFractionRing.liftAlgHom (K := FractionRing (MvPolynomial (Fin d) Kb)) hσ0
      (hind.aevalEquivField.symm z) = σ0 p
    rw [h1, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    rfl
  have hσ0ne : σ0 δ ≠ 0 := fun h0 => hδ0 (hσ0 (by rw [h0, map_zero]))
  letI : Algebra F (FractionRing S) := σ.toRingHom.toAlgebra
  have hσalg : ∀ z : F, algebraMap F (FractionRing S) z = σ z := fun _ => rfl
  set tL := algebraMap S (FractionRing S) ts with htL
  set yF : Fin d → F := fun k => ⟨y k, IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩⟩ with hyF
  have hyFval : ∀ p : MvPolynomial (Fin d) Kb,
      ((aeval (R := Kb) yF p : F) : ZilberPinkLowDim.Sec5.funField V) = aeval y p := fun p => by
    exact MvPolynomial.comp_aeval_apply (f := yF) (IntermediateField.val F) p
  have hroot : Polynomial.aeval tL μ = 0 := by
    have h1 : σ0 δ * Polynomial.aeval tL μ =
        algebraMap S (FractionRing S) (aeval (fun o => Option.elim o ts ys) P) := by
      rw [aeval_range, Finset.mul_sum, hP, aeval_sum_tpow, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have h2 : σ (aeval yF δ * μ.coeff m) = σ0 (pμ m) := by
        apply hσpoly
        rw [IntermediateField.coe_mul, hyFval, hpμ m hm]
      rw [map_mul] at h2
      have h3 : σ (aeval yF δ) = σ0 δ := hσpoly _ _ (hyFval δ)
      rw [h3] at h2
      rw [hσalg, ← mul_assoc, h2]
      simp only [Option.elim, σ0, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', map_mul,
        map_pow, htL]
      ring
    rw [hPS, map_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left hσ0ne
  let pb := IntermediateField.adjoin.powerBasis hθint
  have hmin : minpoly F pb.gen = μ := by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen]
  let Θ0 : IntermediateField.adjoin F {θ} →ₐ[F] FractionRing S :=
    pb.lift tL (by rw [hmin]; exact hroot)
  let eK : IntermediateField.adjoin F {θ} ≃ₐ[F] ZilberPinkLowDim.Sec5.funField V :=
    (IntermediateField.equivOfEq hθtop).trans IntermediateField.topEquiv
  let Θ : ZilberPinkLowDim.Sec5.funField V →+* FractionRing S :=
    Θ0.toRingHom.comp eK.symm.toRingEquiv.toRingHom
  have hΘF : ∀ z : F, Θ (algebraMap F _ z) = σ z := by
    intro z
    change Θ0 (eK.symm (algebraMap F _ z)) = σ z
    rw [AlgEquiv.commutes, AlgHom.commutes]
    rfl
  have hΘθ : Θ θ = tL := by
    have h1 : eK.symm θ = pb.gen := by
      apply eK.injective
      rw [AlgEquiv.apply_symm_apply]
      rfl
    change Θ0 (eK.symm θ) = tL
    rw [h1, PowerBasis.lift_gen]
  have hΘKb : ∀ a : Kb, Θ (algebraMap Kb _ a) = algebraMap Kb (FractionRing S) a := by
    intro a
    rw [IsScalarTower.algebraMap_apply Kb F, hΘF, AlgHom.commutes]
  have hΘy : ∀ k, Θ (y k) = algebraMap S (FractionRing S) (ys k) := by
    intro k
    have h1 : y k = algebraMap F _ (yF k) := rfl
    rw [h1, hΘF, hσpoly (yF k) (X k) (by rw [aeval_X])]
    simp [σ0]
  have hLS : ∀ a : Kb, algebraMap S (FractionRing S) (algebraMap Kb S a) =
      algebraMap Kb (FractionRing S) a := fun a => (IsScalarTower.algebraMap_apply _ _ _ a).symm
  have hΘΦ : ∀ h : MvPolynomial (Option (Fin d)) Kb,
      Θ (Φ h) = algebraMap S (FractionRing S) (aeval (fun o => Option.elim o ts ys) h) := by
    intro h
    rw [hΦ, ringHom_aeval Θ hΘKb, ringHom_aeval (algebraMap S (FractionRing S)) hLS]
    congr 2
    funext o
    cases o with
    | none => exact hΘθ
    | some k => exact hΘy k
  have hΘc : ∀ j, Θ (c j) = algebraMap S (FractionRing S)
      (aeval (fun o => Option.elim o ts ys) (R j) * ws) := by
    intro j
    have h1 := congrArg Θ (hΦR j)
    rw [map_mul, hΘΦ, hΘΦ] at h1
    rw [map_mul, h1, mul_assoc, ← map_mul, hDw, map_one, mul_one]
  have hfK : aeval c f = 0 := by
    rw [← hcq]; exact (toFun_eq_zero_iff' V f).mpr hf
  apply hSL
  rw [map_zero, ringHom_aeval (algebraMap S (FractionRing S)) hLS]
  have h1 := congrArg Θ hfK
  rw [ringHom_aeval Θ hΘKb, map_zero] at h1
  simpa only [hΘc] using h1

end ZilberPinkCurves.LogChart

namespace ZilberPinkCurves.LogChart

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPinkLowDim MvPowerSeries

noncomputable section


/-- **Analytic parametrization of `X(C_∞)` centred off `g = 0`** (adapted from
`ZilberPinkCurves.LogChart.exists_anParam` (`Infra/LogChartAnalytic.lean`), with the centre `x(0)`
of `exists_algParam_avoid`). -/
theorem exists_anParam_avoid {Kb : Type v} [Field Kb] [IsAlgClosed Kb] {Ki : Type u} [NormedField Ki]
    [IsUltrametricDist Ki] [CompleteSpace Ki] [IsAlgClosed Ki] [Algebra Kb Ki] {N : ℕ}
    (V : Set (Fin N → Kb)) (hV : WeakZilberPink.IsIrred V) (d : ℕ)
    (hd : ZilberPinkLowDim.Sec5.vdim V = d) (g : MvPolynomial (Fin N) Kb)
    (hg : g ∉ MvPolynomial.vanishingIdeal Kb V) :
    ∃ (ι : Fin d → Fin N) (x : Fin N → MvPowerSeries (Fin d) Ki) (y₀ : Fin d → Ki) (ρ : ℝ),
      0 < ρ ∧ (∀ i, IsRestricted (fun _ => ρ) (x i)) ∧
      (∀ k, x (ι k) = C (y₀ k) + X k) ∧
      (∀ z : Fin d → Ki, (∀ k, ‖z k‖ ≤ ρ) →
        (fun i => evalPS (x i) z) ∈ ZilberPinkCurves.ptsOver Ki V) ∧
      MvPolynomial.aeval (fun j => constantCoeff (x j)) g ≠ 0 := by
  classical
  obtain ⟨ι, P, D, R, y₀, t₀, hRι, hP0, hPd, hD0, hgv, hsub⟩ :=
    exists_algParam_avoid.{u, v} V hV d hd g hg
  set a0 : Option (Fin d) → Kb := fun o => Option.elim o t₀ y₀ with ha0
  let e : Option (Fin d) → Fin (d + 1) := fun o => Option.elim o (Fin.last d) Fin.castSucc
  have he : Function.Injective e := by
    rintro (_ | k) (_ | k') h
    · rfl
    · exact absurd h.symm (Fin.castSucc_ne_last k')
    · exact absurd h (Fin.castSucc_ne_last k)
    · exact congrArg some (Fin.castSucc_injective _ h)
  let T : Option (Fin d) → MvPowerSeries (Fin (d + 1)) Ki :=
    fun o => C (algebraMap Kb Ki (a0 o)) + X (e o)
  let F : MvPowerSeries (Fin (d + 1)) Ki := MvPolynomial.aeval T P
  have hCconv : ∀ {τ : Type} (x : Ki), (C x : MvPowerSeries τ Ki) ∈ Rigid.convPS Ki τ := by
    intro τ x
    have h := Rigid.coe_mem_convPS (K := Ki) (MvPolynomial.C (σ := τ) x)
    rwa [MvPolynomial.coe_C] at h
  have hTconv : ∀ o, T o ∈ Rigid.convPS Ki (Fin (d + 1)) := fun o =>
    Subring.add_mem _ (hCconv _) (Rigid.X_mem_convPS _)
  have hFconv : F ∈ Rigid.convPS Ki (Fin (d + 1)) := aeval_mem_convPS T hTconv P
  set c : Ki := algebraMap Kb Ki (MvPolynomial.eval a0 (MvPolynomial.pderiv none P)) with hcdef
  have hc : c ≠ 0 := by
    rw [hcdef]; exact (map_ne_zero _).mpr hPd
  obtain ⟨hF0, hF1⟩ := coeff_aeval_translate (Ki := Ki) P a0 e he none
  have hF0' : constantCoeff F = 0 := by
    show constantCoeff (MvPolynomial.aeval T P) = 0
    rw [hF0, show MvPolynomial.eval a0 P = 0 from hP0, map_zero]
  have hF1' : coeff (Finsupp.single (Fin.last d) 1) F = c := hF1
  have hCF : C c⁻¹ * F ∈ Rigid.convPS Ki (Fin (d + 1)) :=
    Subring.mul_mem _ (hCconv _) hFconv
  let φ : Fin (d + 1) → Rigid.convPS Ki (Fin (d + 1)) := fun j =>
    if j = Fin.last d then ⟨C c⁻¹ * F, hCF⟩ else ⟨X j, Rigid.X_mem_convPS j⟩
  have h0 : ∀ j, constantCoeff (φ j : MvPowerSeries (Fin (d + 1)) Ki) = 0 := by
    intro j
    by_cases hj : j = Fin.last d
    · simp only [φ, if_pos hj]; simp [hF0']
    · simp only [φ, if_neg hj]; simp
  let A : Matrix (Fin (d + 1)) (Fin (d + 1)) Ki := fun i j =>
    coeff (Finsupp.single j 1) (φ i : MvPowerSeries (Fin (d + 1)) Ki)
  have hA : IsUnit A.det := by
    have hlow : A.IsLowerTriangular := by
      intro i j hij
      have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
      have hi : i ≠ Fin.last d := fun h => by
        rw [h] at hij'; exact absurd hij' (not_lt.mpr (Fin.le_last j))
      simp only [A, φ, if_neg hi, coeff_X]
      rw [if_neg]
      intro h
      exact hij'.ne' (Finsupp.single_left_injective one_ne_zero h)
    rw [Matrix.det_of_isLowerTriangular A hlow]
    have hdiag : ∀ i, A i i = 1 := by
      intro i
      by_cases hi : i = Fin.last d
      · simp only [A, φ, if_pos hi]
        rw [hi, coeff_C_mul, hF1', inv_mul_cancel₀ hc]
      · simp only [A, φ, if_neg hi, coeff_X, if_true]
    simp [hdiag]
  obtain ⟨ψ, hψ0, -, hψ⟩ := Rigid.exists_right_inverse φ h0 A hA (fun i j => rfl)
  set ψ' : Fin (d + 1) → MvPowerSeries (Fin (d + 1)) Ki := fun j => ψ j with hψ'
  have hsψ : HasSubst ψ' := hasSubst_of_constantCoeff_zero hψ0
  have hψy : ∀ k, ψ' (Fin.castSucc k) = X (Fin.castSucc k) := by
    intro k
    have h := hψ (Fin.castSucc k)
    simp only [φ, if_neg (Fin.castSucc_ne_last k)] at h
    rwa [subst_X hsψ] at h
  have hCsubst : ∀ {τ : Type} (b : Fin (d + 1) → MvPowerSeries τ Ki) (hb : HasSubst b) (x : Ki),
      subst b (C x : MvPowerSeries (Fin (d + 1)) Ki) = C x := fun b hb x => by
    have := (substAlgHom (R := Ki) hb).commutes x
    simpa [MvPowerSeries.algebraMap_apply] using this
  have hψt : subst ψ' F = C c * X (Fin.last d) := by
    have h := hψ (Fin.last d)
    simp only [φ, if_pos rfl] at h
    rw [← coe_substAlgHom hsψ, map_mul, coe_substAlgHom hsψ, hCsubst ψ' hsψ] at h
    rw [← h, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  -- kill the last variable
  let κ : Fin (d + 1) → MvPowerSeries (Fin d) Ki := Fin.lastCases 0 (fun k => X k)
  have hκl : κ (Fin.last d) = 0 := Fin.lastCases_last
  have hκc : ∀ k, κ (Fin.castSucc k) = X k := fun k => Fin.lastCases_castSucc k
  have hκ0 : ∀ j, constantCoeff (κ j) = 0 := by
    intro j
    induction j using Fin.lastCases with
    | last => rw [hκl, map_zero]
    | cast k => rw [hκc]; simp
  have hsκ : HasSubst κ := hasSubst_of_constantCoeff_zero hκ0
  have hκconv : ∀ j, κ j ∈ Rigid.convPS Ki (Fin d) := by
    intro j
    induction j using Fin.lastCases with
    | last => rw [hκl]; exact Subring.zero_mem _
    | cast k => rw [hκc]; exact Rigid.X_mem_convPS k
  set τ : MvPowerSeries (Fin d) Ki := subst κ (ψ' (Fin.last d)) with hτdef
  have hτconv : τ ∈ Rigid.convPS Ki (Fin d) :=
    Rigid.subst_mem_convPS (ψ (Fin.last d)) (fun j => ⟨κ j, hκconv j⟩) hκ0
  have hτ0 : constantCoeff τ = 0 := constantCoeff_subst_eq_zero hsκ hκ0 (hψ0 _)
  set yS : Fin d → MvPowerSeries (Fin d) Ki := fun k => C (algebraMap Kb Ki (y₀ k)) + X k
    with hyS
  set tS : MvPowerSeries (Fin d) Ki := C (algebraMap Kb Ki t₀) + τ with htS
  set Tt : Option (Fin d) → MvPowerSeries (Fin d) Ki := fun o => Option.elim o tS yS with hTt
  have hsubF : ∀ (b : Fin (d + 1) → MvPowerSeries (Fin d) Ki) (hb : HasSubst b),
      subst b F = MvPolynomial.aeval (fun o => C (algebraMap Kb Ki (a0 o)) + b (e o)) P := by
    intro b hb
    have h := MvPolynomial.comp_aeval_apply (R := Kb) (f := T)
      ((substAlgHom (R := Ki) hb).restrictScalars Kb) P
    simp only [AlgHom.coe_restrictScalars', coe_substAlgHom] at h
    rw [h]
    congr 2
    funext o
    simp only [T]
    rw [← coe_substAlgHom hb, map_add, coe_substAlgHom hb, hCsubst b hb, subst_X hb]
  have hsκψ : HasSubst (fun j => subst κ (ψ' j)) :=
    hasSubst_of_constantCoeff_zero fun j => constantCoeff_subst_eq_zero hsκ hκ0 (hψ0 j)
  have hPS : MvPolynomial.aeval Tt P = 0 := by
    have h := congrArg (subst κ) hψt
    rw [subst_comp_subst_apply hsψ hsκ, hsubF _ hsκψ, ← coe_substAlgHom hsκ, map_mul,
      coe_substAlgHom hsκ, hCsubst κ hsκ, subst_X hsκ, hκl, mul_zero] at h
    rw [← h]
    congr 2
    funext o
    cases o with
    | none => rfl
    | some k =>
      simp only [hTt, hyS, Option.elim, e, a0]
      rw [hψy, subst_X hsκ, hκc]
  have hcc : ∀ p : MvPolynomial (Option (Fin d)) Kb,
      constantCoeff (MvPolynomial.aeval Tt p) = algebraMap Kb Ki (MvPolynomial.eval a0 p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C x => simp [MvPowerSeries.algebraMap_apply]
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
    | mul_X p o hp =>
      rw [map_mul, MvPolynomial.aeval_X, map_mul, hp, MvPolynomial.eval_mul, MvPolynomial.eval_X,
        map_mul]
      congr 1
      cases o with
      | none => simp [hTt, htS, hτ0, a0]
      | some k => simp [hTt, hyS, a0]
  set DS := MvPolynomial.aeval Tt D with hDS
  have hTtconv : ∀ o, Tt o ∈ Rigid.convPS Ki (Fin d) := by
    intro o
    cases o with
    | none => exact Subring.add_mem _ (hCconv _) hτconv
    | some k => exact Subring.add_mem _ (hCconv _) (Rigid.X_mem_convPS k)
  have hDSconv : DS ∈ Rigid.convPS Ki (Fin d) := aeval_mem_convPS Tt hTtconv D
  have hDS0 : constantCoeff DS ≠ 0 := by
    rw [hDS, hcc]; exact (map_ne_zero _).mpr hD0
  obtain ⟨U, hU⟩ := Rigid.convPS_isUnit_of_constantCoeff_ne_zero ⟨DS, hDSconv⟩ hDS0
  set w : MvPowerSeries (Fin d) Ki := (((U⁻¹ : (Rigid.convPS Ki (Fin d))ˣ) :
    Rigid.convPS Ki (Fin d)) : MvPowerSeries (Fin d) Ki) with hw
  have hwconv : w ∈ Rigid.convPS Ki (Fin d) := Subtype.property _
  have hDw : DS * w = 1 := by
    have h := congrArg (fun u : Rigid.convPS Ki (Fin d) => (u : MvPowerSeries (Fin d) Ki))
      U.mul_inv
    simp only [hU, Subring.coe_mul, Subring.coe_one] at h
    exact h
  -- algebraic independence of `y₀ + z`
  have hind : ∀ c : MvPolynomial (Fin d) Kb, c ≠ 0 → MvPolynomial.aeval yS c ≠ 0 := by
    intro c hc0 h
    set q : MvPolynomial (Fin d) Ki := MvPolynomial.aeval (fun k =>
      MvPolynomial.C (algebraMap Kb Ki (y₀ k)) + MvPolynomial.X k) c with hq
    have hcoeAll : ∀ c' : MvPolynomial (Fin d) Kb, ((MvPolynomial.aeval (fun k =>
        MvPolynomial.C (algebraMap Kb Ki (y₀ k)) + MvPolynomial.X k) c' : MvPolynomial (Fin d) Ki) :
        MvPowerSeries (Fin d) Ki) = MvPolynomial.aeval yS c' := by
      intro c'
      induction c' using MvPolynomial.induction_on with
      | C x => simp [MvPowerSeries.algebraMap_apply, MvPolynomial.algebraMap_eq]
      | add p q hp hq => rw [map_add, map_add, MvPolynomial.coe_add, hp, hq]
      | mul_X p k hp =>
        rw [map_mul, map_mul, MvPolynomial.coe_mul, hp, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
          MvPolynomial.coe_add, MvPolynomial.coe_C, MvPolynomial.coe_X]
    have hq0 : q = 0 := by
      have hcoe := hcoeAll c
      rw [← hq, h] at hcoe
      exact_mod_cast hcoe
    have hcomp := MvPolynomial.comp_aeval_apply (R := Kb) (f := fun k =>
        MvPolynomial.C (algebraMap Kb Ki (y₀ k)) + MvPolynomial.X (R := Ki) k)
      ((MvPolynomial.aeval (R := Ki) (fun k =>
        MvPolynomial.X k - MvPolynomial.C (algebraMap Kb Ki (y₀ k)))).restrictScalars Kb) c
    simp only [AlgHom.coe_restrictScalars', map_add, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      MvPolynomial.algebraMap_eq, add_sub_cancel] at hcomp
    rw [← hq, hq0, map_zero, ← MvPolynomial.aeval_map_algebraMap Ki,
      MvPolynomial.aeval_X_left_apply] at hcomp
    exact hc0 (MvPolynomial.map_injective _ (algebraMap Kb Ki).injective
      (by rw [← hcomp, map_zero]))
  have hvan := hsub (MvPowerSeries (Fin d) Ki) yS tS w hind hPS hDw
  obtain ⟨x, hx⟩ : ∃ x : Fin N → MvPowerSeries (Fin d) Ki,
      ∀ j, x j = MvPolynomial.aeval Tt (R j) * w := ⟨_, fun _ => rfl⟩
  have hvan' : ∀ f ∈ MvPolynomial.vanishingIdeal Kb V, MvPolynomial.aeval x f = 0 := by
    intro f hf
    have h := hvan f hf
    have hxe : x = fun j => MvPolynomial.aeval (fun o => Option.elim o tS yS) (R j) * w :=
      funext hx
    rw [hxe]; exact h
  have hxconv : ∀ j, x j ∈ Rigid.convPS Ki (Fin d) := fun j => by
    rw [hx]; exact Subring.mul_mem _ (aeval_mem_convPS Tt hTtconv _) hwconv
  obtain ⟨ρ, hρ, hxρ⟩ :=
    Rigid.exists_common_radius (fun j => (⟨x j, hxconv j⟩ : Rigid.convPS Ki (Fin d)))
  have hcw : constantCoeff DS * constantCoeff w = 1 := by
    rw [← map_mul, hDw, map_one]
  have hx0 : (fun j => constantCoeff (x j)) = fun j => algebraMap Kb Ki
      (MvPolynomial.eval a0 (R j) / MvPolynomial.eval a0 D) := by
    funext j
    have hDS' : constantCoeff DS = algebraMap Kb Ki (MvPolynomial.eval a0 D) := by
      rw [hDS, hcc]
    have hw0 : constantCoeff w = (algebraMap Kb Ki (MvPolynomial.eval a0 D))⁻¹ := by
      rw [← hDS']; exact eq_inv_of_mul_eq_one_right hcw
    rw [hx, map_mul, hcc, hw0, map_div₀, div_eq_mul_inv]
  refine ⟨ι, x, fun k => algebraMap Kb Ki (y₀ k), ρ, hρ, hxρ, fun k => ?_, fun z hz => ?_, ?_⟩
  · rw [hx, hRι, map_mul, MvPolynomial.aeval_X, mul_assoc, ← hDS, hDw, mul_one]
    rfl
  · show _ ∈ Rigid.baseExt V
    rw [RigidBaseChange.mem_baseExt_iff]
    intro f hf
    rw [← (evalPS_aeval x hxρ z hz f).2, hvan' f hf, Rigid.evalPS_zero_series]
  · rw [hx0]
    have h := MvPolynomial.aeval_algebraMap_apply (B := Ki)
      (fun j => MvPolynomial.eval a0 (R j) / MvPolynomial.eval a0 D) g
    rw [show (algebraMap Kb Ki ∘ fun j => MvPolynomial.eval a0 (R j) / MvPolynomial.eval a0 D) =
      fun j => algebraMap Kb Ki (MvPolynomial.eval a0 (R j) / MvPolynomial.eval a0 D) from rfl] at h
    rw [h]
    exact (map_ne_zero _).mpr hgv


end

end ZilberPinkCurves.LogChart

namespace ZilberPinkCurves

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5

noncomputable section

/-- A polynomial not vanishing at the centre `x(0)` of a convergent parametrization does not
vanish on a small polydisc. -/
theorem LogChart.exists_radius_ne {Kb : Type v} [Field Kb] {Ki : Type u} [NormedField Ki]
    [IsUltrametricDist Ki] [CompleteSpace Ki] [Algebra Kb Ki] {N d : ℕ}
    (x : Fin N → MvPowerSeries (Fin d) Ki) {ρ : ℝ} (hρ : 0 < ρ)
    (hxρ : ∀ i, MvPowerSeries.IsRestricted (fun _ => ρ) (x i)) (g : MvPolynomial (Fin N) Kb)
    (hg : MvPolynomial.aeval (fun j => MvPowerSeries.constantCoeff (x j)) g ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ρ ∧ ∀ z : Fin d → Ki, (∀ k, ‖z k‖ ≤ δ) →
      MvPolynomial.aeval (fun j => evalPS (x j) z) g ≠ 0 := by
  set p₀ : Fin N → Ki := fun j => MvPowerSeries.constantCoeff (x j) with hp₀
  set F : (Fin N → Ki) → Ki := fun p => MvPolynomial.aeval p g with hF
  have hFc : Continuous F := by
    have : F = fun p => MvPolynomial.eval p (MvPolynomial.map (algebraMap Kb Ki) g) := by
      funext p; simp [hF, MvPolynomial.aeval_def, MvPolynomial.eval_map]
    rw [this]; exact MvPolynomial.continuous_eval _
  have hopen : IsOpen {p | F p ≠ 0} := isOpen_ne_fun hFc continuous_const
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hopen p₀ hg
  set a : Fin N → MvPowerSeries (Fin d) Ki := fun j => x j - MvPowerSeries.C (p₀ j) with ha
  have ha0 : ∀ j, MvPowerSeries.constantCoeff (a j) = 0 := fun j => by simp [ha, hp₀]
  have har : ∀ j, MvPowerSeries.IsRestricted (fun _ => ρ) (a j) := fun j =>
    (hxρ j).sub (MvPowerSeries.isRestricted_C _ _)
  have hη2 : 0 < η / 2 := half_pos hη
  obtain ⟨s₁, hs₁, hs₁v⟩ := Rigid.evalPS_subst hη2 hρ (MvPowerSeries.C (0 : Ki) :
    MvPowerSeries (Fin N) Ki) (MvPowerSeries.isRestricted_C _ _) a ha0 har
  refine ⟨min s₁ ρ, lt_min hs₁ hρ, min_le_right _ _, fun z hz => ?_⟩
  have hzρ : ∀ k, ‖z k‖ ≤ ρ := fun k => (hz k).trans (min_le_right _ _)
  have hzs : ∀ k, ‖z k‖ ≤ s₁ := fun k => (hz k).trans (min_le_left _ _)
  have hxz : ∀ j, evalPS (x j) z = p₀ j + evalPS (a j) z := by
    intro j
    have h := Rigid.evalPS_add_of_isRestricted (har j) (MvPowerSeries.isRestricted_C _ (p₀ j))
      z hzρ
    rw [show a j + MvPowerSeries.C (p₀ j) = x j by rw [ha]; ring, LogChart.evalPS_C] at h
    rw [h]; ring
  apply hball
  rw [Metric.mem_ball, dist_eq_norm]
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hη2.le).2 fun j => ?_) (half_lt_self hη)
  rw [Pi.sub_apply, hxz j, add_sub_cancel_left]
  exact (hs₁v z hzs).1 j

/-- **A chart with a logarithm off `g = 0`** (adapted from `ZilberPinkCurves.exists_logChart`
(`Infra/LogChartExists.lean`)): a `LogChart` of `X` such that `g` does not vanish at any point
`e_{G'}(L(z))`, `z` in the closed unit polydisc. -/
theorem exists_logChart_avoid {Fq : Type w} [Field Fq] [Fintype Fq] {Kb : Type v} [Field Kb]
    [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (G : ProdModule Fq Kb) {Ki : Type u} [NormedField Ki] [IsUltrametricDist Ki]
    [Algebra (RatFunc Fq) Ki] [CinfField Fq Ki] [Algebra Kb Ki]
    [IsScalarTower (RatFunc Fq) Kb Ki]
    (X : Set (Fin G.n → Kb)) (hX : IsIrred X) (d : ℕ) (hd : vdim X = d)
    (g : MvPolynomial (Fin G.n) Kb) (hg : g ∉ MvPolynomial.vanishingIdeal Kb X) :
    ∃ L : Fin G.n → MvPowerSeries (Fin d) Ki, LogChart G Ki X d L ∧
      ∀ z ∈ unitBall Ki d, MvPolynomial.aeval (G.expPt Ki (fun i => evalPS (L i) z)) g ≠ 0 := by
  have : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  have : IsAlgClosed Ki := CinfField.algClosed (Fq := Fq)
  obtain ⟨ι, x, y₀, ρ, hρ, hxρ, hxι, hxV, hxg⟩ :=
    LogChart.exists_anParam_avoid (Ki := Ki) X hX d hd g hg
  obtain ⟨δ, hδ, -, hδg⟩ := LogChart.exists_radius_ne x hρ hxρ g hxg
  obtain ⟨Λ, r, hr, hΛr, hΛ0, hΛlin, hΛe⟩ := LogChart.exists_logSeries G (Ki := Ki)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin G.n → Ki, ∀ i, x₀ i = MvPowerSeries.constantCoeff (x i) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : Fin G.n → MvPowerSeries (Fin d) Ki,
      ∀ i, a i = x i - MvPowerSeries.C (x₀ i) := ⟨_, fun _ => rfl⟩
  have ha0 : ∀ i, MvPowerSeries.constantCoeff (a i) = 0 := fun i => by
    simp [ha, hx₀]
  have har : ∀ i, MvPowerSeries.IsRestricted (fun _ => ρ) (a i) := fun i => by
    rw [ha]; exact (hxρ i).sub (MvPowerSeries.isRestricted_C _ _)
  have hsev := fun i => Rigid.evalPS_subst hr hρ (Λ i) (hΛr i) a ha0 har
  choose s hs hsev using hsev
  obtain ⟨s₀, hs₀, hs₀le⟩ : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ i, s₀ ≤ s i := by
    rcases isEmpty_or_nonempty (Fin G.n) with h | h
    · exact ⟨1, one_pos, fun i => h.elim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min s
      exact ⟨s i₀, hs i₀, hi₀⟩
  have hMconv : ∀ i, MvPowerSeries.subst a (Λ i) ∈ Rigid.convPS Ki (Fin d) := fun i =>
    Rigid.subst_mem_convPS ⟨Λ i, r, hr, hΛr i⟩ (fun j => ⟨a j, ρ, hρ, har j⟩) ha0
  obtain ⟨ρM, hρM, hMρ⟩ :=
    Rigid.exists_common_radius (fun i => (⟨_, hMconv i⟩ : Rigid.convPS Ki (Fin d)))
  obtain ⟨ε, hε0, hεle⟩ : ∃ ε : Ki, ε ≠ 0 ∧ ‖ε‖ ≤ min s₀ (min ρ (min ρM δ)) :=
    LogChart.exists_small (Fq := Fq) (Ki := Ki) (lt_min hs₀ (lt_min hρ (lt_min hρM hδ)))
  have hu := fun i => (smalllog_exists_proof G i (x₀ i))
  choose u₀ hu₀ using hu
  have hεn : 0 < ‖ε‖ := norm_pos_iff.mpr hε0
  obtain ⟨M, hM⟩ : ∃ M : Fin G.n → MvPowerSeries (Fin d) Ki,
      ∀ i, M i = MvPowerSeries.subst a (Λ i) := ⟨_, fun _ => rfl⟩
  have hMε : ∀ i, MvPowerSeries.IsRestricted (fun _ => ‖ε‖) (M i) := fun i => by
    rw [hM]; exact TauCeti.MvPowerSeries.isRestricted_of_le (hMρ i) (fun _ => hεn.le)
      (fun _ => hεle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))))
  obtain ⟨L, hL⟩ : ∃ L : Fin G.n → MvPowerSeries (Fin d) Ki, ∀ i,
      L i = MvPowerSeries.C (u₀ i) + RigidGeomComp.scalePS (fun _ => ε) (M i) :=
    ⟨_, fun _ => rfl⟩
  have hL1 : ∀ i, MvPowerSeries.IsRestricted (fun _ => (1 : ℝ)) (L i) := fun i => by
    rw [hL]; exact (MvPowerSeries.isRestricted_C _ _).add
      (RigidGeomComp.isRestricted_scalePS _ (fun _ => ‖ε‖) (fun _ => rfl) (hMε i))
  -- the key identity
  have hkey : ∀ w ∈ unitBall Ki d, G.expPt Ki (fun i => evalPS (L i) w) =
      fun j => evalPS (x j) (fun k => ε * w k) := by
    intro w hw
    have hεw : ∀ k, ‖ε * w k‖ ≤ ‖ε‖ := fun k => by
      rw [norm_mul]; exact mul_le_of_le_one_right hεn.le (hw k)
    have hεs : ∀ i k, ‖ε * w k‖ ≤ s i := fun i k =>
      (hεw k).trans (hεle.trans ((min_le_left _ _).trans (hs₀le i)))
    have hερ : ∀ k, ‖ε * w k‖ ≤ ρ := fun k =>
      (hεw k).trans (hεle.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hLw : ∀ i, evalPS (L i) w = u₀ i +
        evalPS (Λ i) (fun j => evalPS (a j) (fun k => ε * w k)) := by
      intro i
      rw [hL, Rigid.evalPS_add_of_isRestricted (MvPowerSeries.isRestricted_C _ _)
        (RigidGeomComp.isRestricted_scalePS _ (fun _ => ‖ε‖) (fun _ => rfl) (hMε i)) w hw,
        LogChart.evalPS_C, RigidGeomComp.evalPS_scalePS, hM, (hsev i _ (hεs i)).2]
    have haw : ∀ j, evalPS (a j) (fun k => ε * w k) =
        evalPS (x j) (fun k => ε * w k) - x₀ j := by
      intro j
      have h := Rigid.evalPS_add_of_isRestricted (har j) (MvPowerSeries.isRestricted_C _ (x₀ j))
        (fun k => ε * w k) hερ
      rw [show a j + MvPowerSeries.C (x₀ j) = x j by rw [ha]; ring, LogChart.evalPS_C] at h
      rw [h]; ring
    have hsmall : ∀ j, ‖evalPS (a j) (fun k => ε * w k)‖ ≤ r :=
      fun j => (hsev j _ (hεs j)).1 j
    have hΛA := hΛe _ hsmall
    have hu₀' : G.expPt Ki u₀ = x₀ := funext fun i => (hu₀ i).1
    calc G.expPt Ki (fun i => evalPS (L i) w)
        = G.expPt Ki (u₀ + fun i => evalPS (Λ i) (fun j => evalPS (a j) (fun k => ε * w k))) := by
          congr 1; funext i; rw [hLw]; rfl
      _ = G.expPt Ki u₀ +
            G.expPt Ki (fun i => evalPS (Λ i) (fun j => evalPS (a j) (fun k => ε * w k))) :=
          ALProof.expPt_add G _ _
      _ = _ := by
          rw [hu₀', hΛA]; funext j; simp only [Pi.add_apply, haw]; ring
  have hερ' : ∀ w ∈ unitBall Ki d, ∀ k, ‖ε * w k‖ ≤ ρ := fun w hw k => by
    rw [norm_mul]
    exact (mul_le_of_le_one_right hεn.le (hw k)).trans
      (hεle.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hcoeff : ∀ i k, MvPowerSeries.coeff (Finsupp.single k 1) (L i) =
      ε * MvPowerSeries.coeff (Finsupp.single k 1) (x i) := by
    intro i k
    have hk0 : Finsupp.single k 1 ≠ 0 := by simp
    rw [hL, map_add, MvPowerSeries.coeff_C, if_neg hk0, zero_add, RigidGeomComp.coeff_scalePS,
      Finsupp.prod_single_index (by simp), pow_one, hM, LogChart.coeff_single_subst a ha0]
    simp only [hΛlin, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      ha, map_sub, MvPowerSeries.coeff_C, if_neg hk0, sub_zero]
    ring
  have hεδ : ∀ w ∈ unitBall Ki d, ∀ k, ‖ε * w k‖ ≤ δ := fun w hw k => by
    rw [norm_mul]
    exact (mul_le_of_le_one_right hεn.le (hw k)).trans
      (hεle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  refine ⟨L, ⟨hL1, fun w hw => ?_, fun w hw w' hw' h => ?_, ?_⟩, fun w hw => ?_⟩
  · rw [hkey w hw]
    exact hxV _ (hερ' w hw)
  · simp only at h
    rw [hkey w hw, hkey w' hw'] at h
    funext k
    have h1 := congrFun h (ι k)
    simp only [hxι, LogChart.evalPS_C_add_X] at h1
    exact mul_left_cancel₀ hε0 (add_left_cancel h1)
  · rw [Fintype.linearIndependent_iff]
    intro g hg k
    have h1 := congrFun hg (ι k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcoeff, hxι, map_add,
      MvPowerSeries.coeff_C, MvPowerSeries.coeff_X, Pi.zero_apply] at h1
    simp only [Finsupp.single_eq_zero, one_ne_zero, if_false, zero_add, mul_ite, mul_one,
      mul_zero, Finsupp.single_left_inj one_ne_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at h1
    exact (mul_eq_zero.mp h1).resolve_right hε0
  · rw [hkey w hw]
    exact hδg _ (hεδ w hw)

end

end ZilberPinkCurves
