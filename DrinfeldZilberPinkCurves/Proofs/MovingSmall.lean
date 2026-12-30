module

public import DrinfeldZilberPinkCurves.Infra.MovingDefs
public import DrinfeldZilberPinkLowDim.Proofs.Sec9SmallHeight

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# `prop:moving`: [LD, Lemma 9.7] (`lem:smallheight`) without the fixed field

Manuscript: release v0.1.0, proof of `prop:moving`, second change: "in [LD, Lemma 9.7] the bounds
`𝔥(D^{(ν)} s_{j,N}) ≤ 𝔥(s_{j,N})` and `𝔥(D^{(ν)} a_α) = 0` are replaced by
`𝔥(D^{(ν)} s_{j,N}) ≤ c_{D_0} 𝔥(s_{j,N})` ... So [LD, Lemma 9.7] becomes the following statement:
`𝔥(e) ≤ c_{D_0} B' (N+1)^{3d'} q^{-N}`."

The proof of [LD, Lemma 9.7] in `ZilberPinkLowDim` (`Sec9CstarBasis`, `Sec9CstarSpan`,
`Sec9SmallHeight`) uses the hypotheses `x_j ∈ Λ_j^*`, `a_α ∈ K^*` and the pole clause of
`TruncML` only through the entry bound `CstarSpan.entry_height`. The three theorems below are
copies of `CstarBasis.cstar_span_basis_proof`, `CstarSpan.cstar_span_proof` and
`SmallHeightParts.smallheight_proof` (adapted from those, same proofs) that take
`MovingDefs.TruncMLCore` (no pole clause, `(K^sep)^*` in place of `K^*`), `a_α ∈ (K^sep)^*` and the
entry bound `MovingDefs.EntryBound` as a hypothesis. In the moving setting the entry bound is
`MovingEntry.entry_height_moving` (from `lem:hassevar`); its constant is `c_{D_0}` times the old one,
so `B'` absorbs `c_{D_0}`.

Author: `arago-opus` (2026-12-30), copying `opus-zpl-f9c`, `opus-zpl-f9d`, `opus-zpl-s9m`.
-/

universe v w

namespace ZilberPinkCurves.MovingSmall

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim.Sec9Draft Filter
open ZilberPinkLowDim.Sec9Proofs.DetKernel ZilberPinkLowDim.Sec9Proofs.CstarBasis
open ZilberPinkLowDim.Sec9Proofs.SmallHeightParts ZilberPinkLowDim.Sec9Proofs
open ZilberPinkLowDim ZilberPinkCurves
open scoped ENNReal Pointwise

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb] [IsAlgClosed Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (p : ℕ) [Fact p.Prime] [CharP Kb p] (w : ℕ) (U : Ultrafilter ℕ) (M : ℕ → ℝ)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 4000000 in
/-- Adapted from `ZilberPinkLowDim.Sec9Proofs.CstarBasis.cstar_span_basis_proof` (`Sec9CstarBasis`). -/
theorem cstar_span_basis_core (hq : Fintype.card Fq = p ^ w) (hU : UltraSetting U M)
    (G : ProdModule Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (t₀ : Kb) (ht₀ : IsSeparating Fq K t₀) (D : HasseStr ℤ (Ksep K))
    (hD : D.IsTaylor (algebraMap K (Ksep K) ⟨t₀, ht₀.1⟩))
    (Zc : Fin G.cd.ℓ → ℤ → Kb) (hZc : ∀ lam, IsAdmissibleSeries (G.cd.ψ lam) K (Zc lam))
    (x : Fin G.n → Kst (Kb := Kb) U)
    (hxh : ∀ j, hgt (Fq := Fq) U M (x j) < ⊤)
    (Y : Fin G.n → Kst (Kb := Kb) U) (c : Fin G.n → ℕ → Kst (Kb := Kb) U)
    (hTr : MovingDefs.TruncMLCore p w U M G K D Zc x Y c)
    (t d₀ : ℕ) (α : Fin t → (Fin G.n →₀ ℕ)) (hα : ∀ k, (α k).degree ≤ d₀)
    (hαinj : Function.Injective α)
    (a : Fin t → Kst (Kb := Kb) U)
    (ha : ∀ k, a k ∈ upowOf U (Ksep K : Set Kb) ∧ hgt (Fq := Fq) U M (a k) = 0) (ha0 : a ≠ 0)
    (hrel : ∑ k, a k * ∏ j, x j ^ (α k j) = 0)
    (hE : MovingDefs.EntryBound p w U M G K D Zc x Y c d₀ a) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ N : ℕ, ∃ (l : ℕ) (β : Fin l → Kb)
      (Sp : Finset (MvPolynomial (Fin G.n ⊕ Fin t) (frakL U K D))),
      (∀ i, β i ∈ Ksep K) ∧ (l : ℝ) ≤ B₀ * ((N : ℝ) + 1) ^ (d₀ + 1) ∧
      Submodule.span (frakL U K D) (Sp : Set (MvPolynomial (Fin G.n ⊕ Fin t) (frakL U K D))) =
        idealW U (frakL U K D) (d₀ + 1)
          (fun j => x j - uTrunc p w U G (AlgEquiv.refl : Kb ≃ₐ[K] Kb) (fun j => Zc (G.cd.cls j))
            c Y j N) a ∧
      ∀ P ∈ Sp, ∀ m, ∃ b : Fin l → Kst (Kb := Kb) U, (∀ i, b i ∈ Cstar U K D) ∧
        ((P.coeff m : frakL U K D) : Kst (Kb := Kb) U) = ∑ i, b i * dg U (β i) := by
  classical
  set L := frakL U K D with hLdef
  set I := idealW U L (d₀ + 1) x a with hIdef
  have hfd : FiniteDimensional L I :=
    Submodule.finiteDimensional_of_le (inf_le_left : I ≤ MvPolynomial.restrictTotalDegree _ L _)
  obtain ⟨B, hB⟩ := (Submodule.fg_iff_finiteDimensional I).2 hfd
  -- a common denominator for the coefficients of `B`
  letI : Algebra ↥(algA U K D ⊔ algB U K D) L := (iotaL (U := U) (K := K) D).toAlgebra
  haveI : IsFractionRing ↥(algA U K D ⊔ algB U K D) L := isFractionRing_frakL (U := U) (K := K) D
  let coeffs : Finset L := B.biUnion fun b => b.support.image b.coeff
  obtain ⟨b0, hb0⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors ↥(algA U K D ⊔ algB U K D)) coeffs
  set dd : L := algebraMap ↥(algA U K D ⊔ algB U K D) L b0 with hdd
  have hdd0 : dd ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b0.2
  have hint : ∀ cc : L, ∃ S : Finset Kb, cc ∈ coeffs →
      (S : Set Kb) ⊆ (Ksep K : Set Kb) ∧ InSpan U K D S ((dd * cc : L) : Kst (Kb := Kb) U) := by
    intro cc
    by_cases hcc : cc ∈ coeffs
    · obtain ⟨r, hr⟩ := hb0 cc hcc
      have hr' : ((dd * cc : L) : Kst (Kb := Kb) U) = (r : Kst (Kb := Kb) U) := by
        rw [← Algebra.smul_def, ← hr]; rfl
      obtain ⟨S, hS, hSp⟩ := exists_inSpan_of_mem_sup (U := U) (K := K) (D := D) r.2
      exact ⟨S, fun _ => ⟨hS, hr' ▸ hSp⟩⟩
    · exact ⟨∅, fun h => absurd h hcc⟩
  choose Sof hSof using hint
  set S0 : Finset Kb := coeffs.biUnion Sof with hS0
  have hS0K : (S0 : Set Kb) ⊆ (Ksep K : Set Kb) := by
    intro β hβ
    obtain ⟨cc, hcc, hβc⟩ := Finset.mem_biUnion.1 hβ
    exact (hSof cc hcc).1 hβc
  set Sp1 : Finset (MvPolynomial (Fin G.n ⊕ Fin t) L) := B.image fun P => dd • P with hSp1
  have hSp1span : Submodule.span L (Sp1 : Set (MvPolynomial (Fin G.n ⊕ Fin t) L)) = I := by
    rw [hSp1, Finset.coe_image, Set.image_smul, Submodule.span_smul_eq_of_isUnit _ _
      (IsUnit.mk0 dd hdd0), hB]
  have hSp1I : ∀ P ∈ Sp1, P ∈ I := fun P hP => by
    rw [← hSp1span]; exact Submodule.subset_span hP
  have hSp1c : ∀ P ∈ Sp1, ∀ m, InSpan U K D S0 ((P.coeff m : L) : Kst (Kb := Kb) U) := by
    intro P hP m
    obtain ⟨P0, hP0, rfl⟩ := Finset.mem_image.1 hP
    rw [MvPolynomial.coeff_smul, smul_eq_mul]
    by_cases hm : m ∈ P0.support
    · have hcc : P0.coeff m ∈ coeffs :=
        Finset.mem_biUnion.2 ⟨P0, hP0, Finset.mem_image_of_mem _ hm⟩
      exact inSpan_mono (Finset.subset_biUnion_of_mem Sof hcc) (hSof _ hcc).2
    · rw [MvPolynomial.notMem_support_iff.1 hm, mul_zero, Subfield.coe_zero]
      exact inSpan_zero _
  have hCL : ∀ y, y ∈ Cstar U K D → y ∈ L := fun y hy => Subfield.subset_closure (Or.inr hy)
  have hdgL : ∀ z ∈ Ksep K, dg U z ∈ L := fun z hz => Subfield.subset_closure (Or.inl ⟨z, hz, rfl⟩)
  have hzK : ∀ j (i : ℤ), Zc (G.cd.cls j) i ∈ Ksep K := fun j i =>
    mem_separableClosure_iff.2 ((hZc (G.cd.cls j)).2.2.1 i)
  refine ⟨(S0.card : ℝ) * ((G.n : ℝ) + 1) ^ (d₀ + 1), by positivity, fun N => ?_⟩
  -- the `z_{j,-i}`, `i ≤ N`
  set W : Finset Kb := insert 1 (Finset.univ.biUnion fun j : Fin G.n =>
    (Finset.range (N + 1)).image fun i : ℕ => Zc (G.cd.cls j) (-(i : ℤ))) with hW
  have h1W : (1 : Kb) ∈ W := Finset.mem_insert_self _ _
  have hWK : (W : Set Kb) ⊆ (Ksep K : Set Kb) := by
    intro β hβ
    rcases Finset.mem_insert.1 hβ with rfl | hβ
    · exact (Ksep K).one_mem
    · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hβ
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hj
      exact hzK j _
  have hu : ∀ j, ∃ hL : uTrunc p w U G (AlgEquiv.refl : Kb ≃ₐ[K] Kb) (fun j => Zc (G.cd.cls j))
      c Y j N ∈ L, InSpan U K D W (uTrunc p w U G (AlgEquiv.refl : Kb ≃ₐ[K] Kb)
        (fun j => Zc (G.cd.cls j)) c Y j N) := by
    intro j
    obtain ⟨γ, hγ, hγu⟩ := hTr.2.2.2.2.2.2.1 j N
    have hγu' : uTrunc p w U G (AlgEquiv.refl : Kb ≃ₐ[K] Kb) (fun j => Zc (G.cd.cls j)) c Y j N =
        ∑ i ∈ Finset.range (N + 1), γ i * dg U (Zc (G.cd.cls j) (-(i : ℤ))) := hγu
    rw [hγu']
    refine ⟨Subfield.sum_mem _ fun i _ => Subfield.mul_mem _ (hCL _ (hγ i)) (hdgL _ (hzK j _)),
      inSpan_mono ?_ (inSpan_of_sum (Finset.range (N + 1)) _ γ hγ)⟩
    intro β hβ
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hβ⟩)
  let wv : Fin G.n ⊕ Fin t → L := Sum.elim (fun j => ⟨_, (hu j).1⟩) 0
  have hwv : ∀ i, InSpan U K D W ((wv i : L) : Kst (Kb := Kb) U) := by
    rintro (j | k)
    · exact (hu j).2
    · exact inSpan_zero _
  set Sfin : Finset Kb := S0 * W ^ (d₀ + 1) with hSfin
  have hSfinK : (Sfin : Set Kb) ⊆ (Ksep K : Set Kb) :=
    subset_ksep_mul K hS0K (subset_ksep_pow K hWK _)
  set l := Sfin.card with hl
  let β : Fin l → Kb := fun i => (Sfin.equivFin.symm i : Kb)
  set yN : Fin G.n → Kst (Kb := Kb) U := fun j => x j - uTrunc p w U G
    (AlgEquiv.refl : Kb ≃ₐ[K] Kb) (fun j => Zc (G.cd.cls j)) c Y j N with hyN
  have hev : ∀ i, Sum.elim yN a i + algebraMap L (Kst (Kb := Kb) U) (wv i) = Sum.elim x a i := by
    rintro (j | k)
    · exact sub_add_cancel (x j) _
    · show a k + ((0 : L) : Kst (Kb := Kb) U) = a k
      rw [Subfield.coe_zero, add_zero]
  have hev' : ∀ i, Sum.elim x a i + algebraMap L (Kst (Kb := Kb) U) ((-wv) i) = Sum.elim yN a i := by
    intro i
    rw [← hev i, Pi.neg_apply, map_neg]; ring
  refine ⟨l, β, Sp1.image (CstarBasis.transl wv), fun i => hSfinK (Sfin.equivFin.symm i).2, ?_, ?_, ?_⟩
  · -- the count
    have hWc : W.card ≤ G.n * (N + 1) + 1 := by
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine (Finset.card_biUnion_le).trans ?_
      calc ∑ j : Fin G.n, ((Finset.range (N + 1)).image fun i : ℕ => Zc (G.cd.cls j) (-(i : ℤ))).card
          ≤ ∑ _j : Fin G.n, (N + 1) := Finset.sum_le_sum fun j _ =>
            Finset.card_image_le.trans (Finset.card_range _).le
        _ = G.n * (N + 1) := by simp
    have hlc : l ≤ S0.card * (W.card ^ (d₀ + 1)) :=
      Finset.card_mul_le.trans (Nat.mul_le_mul_left _ Finset.card_pow_le)
    have hW' : (W.card : ℝ) ≤ ((G.n : ℝ) + 1) * ((N : ℝ) + 1) := by
      have : (W.card : ℝ) ≤ (G.n : ℝ) * (N + 1) + 1 := by exact_mod_cast hWc
      nlinarith [(Nat.cast_nonneg G.n : (0 : ℝ) ≤ G.n), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    calc (l : ℝ) ≤ S0.card * (W.card : ℝ) ^ (d₀ + 1) := by exact_mod_cast hlc
      _ ≤ S0.card * (((G.n : ℝ) + 1) * ((N : ℝ) + 1)) ^ (d₀ + 1) := by gcongr
      _ = _ := by rw [mul_pow]; ring
  · -- the span
    rw [Finset.coe_image, show ⇑(CstarBasis.transl wv) = ⇑(CstarBasis.transl wv).toLinearMap from rfl,
      Submodule.span_image]
    erw [hSp1span]
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun P hP => ?_) fun Q hQ => ?_
    · obtain ⟨hPd, hPe⟩ := hP
      refine ⟨?_, ?_⟩
      · rw [SetLike.mem_coe, MvPolynomial.mem_restrictTotalDegree] at hPd ⊢
        exact (totalDegree_transl wv P).trans hPd
      · show MvPolynomial.aeval (Sum.elim yN a) (CstarBasis.transl wv P) = 0
        rw [aeval_transl]
        simp only [hev]
        exact hPe
    · obtain ⟨hQd, hQe⟩ := hQ
      refine ⟨CstarBasis.transl (-wv) Q, ⟨?_, ?_⟩, ?_⟩
      · rw [SetLike.mem_coe, MvPolynomial.mem_restrictTotalDegree] at hQd ⊢
        exact (totalDegree_transl _ Q).trans hQd
      · show MvPolynomial.aeval (Sum.elim x a) (CstarBasis.transl (-wv) Q) = 0
        rw [aeval_transl]
        simp only [hev']
        exact hQe
      · show CstarBasis.transl wv (CstarBasis.transl (-wv) Q) = Q
        have := transl_neg (-wv) Q
        rwa [neg_neg] at this
  · -- the coefficients
    intro P hP m
    obtain ⟨P1, hP1, rfl⟩ := Finset.mem_image.1 hP
    have hP1d : P1.totalDegree ≤ d₀ + 1 :=
      (MvPolynomial.mem_restrictTotalDegree _ _ _).1 (hSp1I P1 hP1).1
    obtain ⟨bb, hbb, hbbe⟩ :=
      (good_translate h1W wv hwv S0 (d₀ + 1) P1 hP1d (hSp1c P1 hP1)).2 m
    refine ⟨fun i => bb (β i), fun i => hbb _, ?_⟩
    rw [hbbe, ← Finset.sum_coe_sort Sfin (fun β => bb β * dg U β)]
    exact (Equiv.sum_comp Sfin.equivFin.symm (fun β : Sfin => bb (β : Kb) * dg U (β : Kb))).symm

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
/-- Adapted from `ZilberPinkLowDim.Sec9Proofs.CstarSpan.cstar_span_proof` (`Sec9CstarSpan`). -/
theorem cstar_span_core (hq : Fintype.card Fq = p ^ w) (hU : UltraSetting U M)
    (G : ProdModule Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (t₀ : Kb) (ht₀ : IsSeparating Fq K t₀) (D : HasseStr ℤ (Ksep K))
    (hD : D.IsTaylor (algebraMap K (Ksep K) ⟨t₀, ht₀.1⟩))
    (Zc : Fin G.cd.ℓ → ℤ → Kb) (hZc : ∀ lam, IsAdmissibleSeries (G.cd.ψ lam) K (Zc lam))
    (x : Fin G.n → Kst (Kb := Kb) U)
    (hxh : ∀ j, hgt (Fq := Fq) U M (x j) < ⊤)
    (Y : Fin G.n → Kst (Kb := Kb) U) (c : Fin G.n → ℕ → Kst (Kb := Kb) U)
    (hTr : MovingDefs.TruncMLCore p w U M G K D Zc x Y c)
    (t d₀ : ℕ) (α : Fin t → (Fin G.n →₀ ℕ)) (hα : ∀ k, (α k).degree ≤ d₀)
    (hαinj : Function.Injective α)
    (a : Fin t → Kst (Kb := Kb) U)
    (ha : ∀ k, a k ∈ upowOf U (Ksep K : Set Kb) ∧ hgt (Fq := Fq) U M (a k) = 0) (ha0 : a ≠ 0)
    (hrel : ∑ k, a k * ∏ j, x j ^ (α k j) = 0)
    (hE : MovingDefs.EntryBound p w U M G K D Zc x Y c d₀ a) :
    ∃ B₁ : ℝ, 0 ≤ B₁ ∧ ∀ N : ℕ, ∃ (l : ℕ) (β : Fin l → Kb)
      (Sp : Finset (MvPolynomial (Fin G.n ⊕ Fin t) (frakL U K D))),
      (∀ i, β i ∈ Ksep K) ∧ (l : ℝ) ≤ B₁ * ((N : ℝ) + 1) ^ (d₀ + 1) ∧
      Submodule.span (frakL U K D) (Sp : Set (MvPolynomial (Fin G.n ⊕ Fin t) (frakL U K D))) =
        idealW U (frakL U K D) (d₀ + 1)
          (fun j => x j - uTrunc p w U G (AlgEquiv.refl : Kb ≃ₐ[K] Kb) (fun j => Zc (G.cd.cls j))
            c Y j N) a ∧
      ∀ P ∈ Sp, ∀ m, ∃ b : Fin l → Kst (Kb := Kb) U,
        (∀ i, b i ∈ Cstar U K D ∧ hgt (Fq := Fq) U M (b i) ≤
          ENNReal.ofReal (B₁ * ((N : ℝ) + 1) ^ (2 * (d₀ + 1)) *
            (Fintype.card Fq : ℝ) ^ (-(N : ℤ)))) ∧
        ((P.coeff m : frakL U K D) : Kst (Kb := Kb) U) = ∑ i, b i * dg U (β i) := by
  classical
  have hDit : D.IsIterative := isIterative_of_taylor K t₀ ht₀ D hD
  obtain ⟨B₀, hB₀, hH1⟩ := cstar_span_basis_core p w U M hq hU G hG hmax K hK t₀ ht₀ D hD Zc hZc x hxh Y c hTr t d₀ α hα hαinj a ha ha0 hrel hE
  obtain ⟨C, hC, hent⟩ := hE
  set T := (Finsupp.finite_of_degree_le (σ := Fin G.n ⊕ Fin t) (d₀ + 1)).toFinset with hT
  set μ := T.card with hμ
  refine ⟨max B₀ (2 * (μ : ℝ) ^ 2 * B₀ ^ 2 * C), le_max_of_le_left hB₀, fun N => ?_⟩
  obtain ⟨l, β, Sp0, hβ, hl, hSp0, hco⟩ := hH1 N
  set yv : Fin G.n ⊕ Fin t → Kst (Kb := Kb) U := Sum.elim (fun j => x j - uTrunc p w U G
    (AlgEquiv.refl : Kb ≃ₐ[K] Kb) (fun j => Zc (G.cd.cls j)) c Y j N) a with hyv
  set L := frakL U K D with hL
  have hmT : ∀ m : T, m.1.degree ≤ d₀ + 1 := fun m => by
    have h := (Set.Finite.mem_toFinset _).1 m.2
    exact h
  let ι := Fin l × T
  let wc : ι → Kst (Kb := Kb) U := fun im => dg U (β im.1) * im.2.1.prod fun i e => yv i ^ e
  have hyS : ∀ i, yv i ∈ Sst U K := by
    intro i
    rcases i with j | k
    · exact mem_Sst_of_upowOf U K _ (hTr.2.2.1 j N).2
    · exact mem_Sst_of_upowOf U K _ (ha k).1
  have hw : ∀ im, wc im ∈ Sst U K := fun im =>
    Subfield.mul_mem _ (CstarSpan.dg_mem_Sst U K _ (hβ _))
      (Subfield.prod_mem _ fun i _ => Subfield.pow_mem _ (hyS i) _)
  set q : ℝ := (Fintype.card Fq : ℝ) ^ (-(N : ℤ)) with hq'
  have hq0 : 0 ≤ q := by positivity
  set ε : ℝ≥0∞ := ENNReal.ofReal (C * q) with hε
  obtain ⟨F, v, hv, hv0, hsp⟩ := cstar_kernel U M K D hDit hU.2.1 wc hw ε
    (fun ν im => hent N ν _ (hβ _) _ (hmT im.2))
  have hCL : ∀ y, y ∈ Cstar U K D → y ∈ L := fun y hy => Subfield.subset_closure (Or.inr hy)
  have hβL : ∀ i, dg U (β i) ∈ L := fun i => Subfield.subset_closure (Or.inl ⟨β i, hβ i, rfl⟩)
  let βL : Fin l → L := fun i => ⟨_, hβL i⟩
  -- the polynomial with coefficient vector `bb`
  let poly : (ι → L) → MvPolynomial (Fin G.n ⊕ Fin t) L := fun bb =>
    ∑ im : ι, MvPolynomial.monomial im.2.1 (bb im * βL im.1)
  have hpoly_coeff : ∀ bb m, ((poly bb).coeff m : Kst (Kb := Kb) U) =
      ∑ i, (if hm : m ∈ T then (bb (i, ⟨m, hm⟩) : Kst (Kb := Kb) U) else 0) * dg U (β i) := by
    intro bb m
    simp only [poly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hm : m ∈ T
    · rw [dif_pos hm, Finset.sum_eq_single (⟨m, hm⟩ : T)]
      · rw [if_pos rfl]; push_cast; rfl
      · intro m' _ hne
        rw [if_neg fun h => hne (Subtype.ext h)]; rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dif_neg hm, zero_mul]
      refine Finset.sum_eq_zero fun m' _ => ?_
      rw [if_neg fun (h : m'.1 = m) => hm (by rw [← h]; exact m'.2)]; rfl
  have hpoly_eval : ∀ bb, MvPolynomial.aeval (R := L) yv (poly bb) =
      ∑ im, (bb im : Kst (Kb := Kb) U) * wc im := by
    intro bb
    simp only [poly, map_sum, MvPolynomial.aeval_monomial]
    refine Finset.sum_congr rfl fun im _ => ?_
    simp only [wc, βL]
    rw [show algebraMap L (Kst (Kb := Kb) U) (bb im * ⟨dg U (β im.1), hβL im.1⟩) =
      (bb im : Kst (Kb := Kb) U) * dg U (β im.1) from rfl]
    ring
  have hpoly_deg : ∀ bb, poly bb ∈ MvPolynomial.restrictTotalDegree (Fin G.n ⊕ Fin t) L (d₀ + 1) := by
    intro bb
    refine Submodule.sum_mem _ fun im _ => ?_
    rw [MvPolynomial.mem_restrictTotalDegree]
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    exact hmT im.2
  have hpoly_lin : ∀ (s : Finset ι) (lam : ι → L) (bb : ι → ι → L),
      poly (∑ k ∈ s, lam k • bb k) = ∑ k ∈ s, lam k • poly (bb k) := by
    intro s lam bb
    simp only [poly, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun im _ => ?_
    rw [Finset.sum_apply, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, MvPolynomial.smul_monomial, smul_eq_mul]
  -- the spanning family
  let vL : ι → ι → L := fun k im => if hk : k ∈ F then ⟨v k im, hCL _ (hv k hk im).1⟩ else 0
  have hvL : ∀ k ∈ F, ∀ im, (vL k im : Kst (Kb := Kb) U) = v k im := fun k hk im => by
    simp only [vL, dif_pos hk]
  have hz : (0 : Kst (Kb := Kb) U) ∈ Cstar U K D :=
    mem_cstar_of U K D 0 (Sst U K).zero_mem fun ν _ => Dst_zero_el U K D ν
  refine ⟨l, β, F.image fun k => poly (vL k), hβ, hl.trans ?_, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · -- the span
    have hmemI : ∀ P, P ∈ idealW U L (d₀ + 1) (fun j => x j - uTrunc p w U G
        (AlgEquiv.refl : Kb ≃ₐ[K] Kb) (fun j => Zc (G.cd.cls j)) c Y j N) a ↔
        P ∈ MvPolynomial.restrictTotalDegree (Fin G.n ⊕ Fin t) L (d₀ + 1) ∧
          MvPolynomial.aeval (R := L) yv P = 0 := fun P => Iff.rfl
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · intro P hP
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hP
      refine (hmemI _).2 ⟨hpoly_deg _, ?_⟩
      rw [hpoly_eval]
      rw [← hv0 k hk]
      exact Finset.sum_congr rfl fun im _ => by rw [hvL k hk im]
    · rw [← hSp0]
      refine Submodule.span_le.2 fun P hP => ?_
      have hPI := (hmemI P).1 (hSp0 ▸ Submodule.subset_span hP)
      choose bf hbf using fun m => hco P hP m
      let bP : ι → L := fun im => ⟨bf im.2.1 im.1, hCL _ ((hbf im.2.1).1 im.1)⟩
      have hPeq : P = poly bP := by
        ext m
        rw [hpoly_coeff]
        by_cases hm : m ∈ T
        · rw [(hbf m).2]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [dif_pos hm]
        · simp only [dif_neg hm, zero_mul, Finset.sum_const_zero]
          have : P.coeff m = 0 := by
            by_contra hne
            apply hm
            refine (Set.Finite.mem_toFinset _).2 ?_
            exact (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 hne)).trans
              ((MvPolynomial.mem_restrictTotalDegree _ _ _).1 hPI.1)
          rw [this]; rfl
      have hrel0 : ∑ im, (bP im : Kst (Kb := Kb) U) * wc im = 0 := by
        rw [← hpoly_eval, ← hPeq]; exact hPI.2
      have hb := hsp (fun im => (bP im : Kst (Kb := Kb) U)) (fun im => (hbf im.2.1).1 im.1) hrel0
      have hbL : bP = ∑ k ∈ F, bP k • vL k := by
        funext im
        apply Subtype.ext
        have := congrFun hb im
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
        rw [this]
        push_cast
        exact Finset.sum_congr rfl fun k hk => by rw [hvL k hk im]
      rw [hPeq, hbL, hpoly_lin]
      exact Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image.2 ⟨k, hk, rfl⟩)))
  · -- coefficients
    intro P hP m
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hP
    refine ⟨fun i => if hm : m ∈ T then v k (i, ⟨m, hm⟩) else 0, fun i => ⟨?_, ?_⟩, ?_⟩
    · split_ifs with hm
      · exact (hv k hk _).1
      · exact hz
    · split_ifs with hm
      · refine (hv k hk _).2.trans ?_
        rw [hε, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
          ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hcard : (Fintype.card ι : ℝ) = l * μ := by
          simp [ι, Fintype.card_prod, Fintype.card_fin, hμ]
        rw [hcard]
        have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
        have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
        have hl2 : (l : ℝ) ^ 2 ≤ (B₀ * ((N : ℝ) + 1) ^ (d₀ + 1)) ^ 2 := pow_le_pow_left₀ hl0 hl 2
        have hmax : 2 * (μ : ℝ) ^ 2 * B₀ ^ 2 * C ≤ max B₀ (2 * (μ : ℝ) ^ 2 * B₀ ^ 2 * C) :=
          le_max_right _ _
        calc 2 * ((l : ℝ) * μ) ^ 2 * (C * q)
            = 2 * (μ : ℝ) ^ 2 * C * q * (l : ℝ) ^ 2 := by ring
          _ ≤ 2 * (μ : ℝ) ^ 2 * C * q * (B₀ * ((N : ℝ) + 1) ^ (d₀ + 1)) ^ 2 :=
            mul_le_mul_of_nonneg_left hl2 (by positivity)
          _ = (2 * (μ : ℝ) ^ 2 * B₀ ^ 2 * C) * ((N : ℝ) + 1) ^ (2 * (d₀ + 1)) * q := by ring
          _ ≤ _ := by gcongr
      · rw [hgt, frakH_zero]; exact zero_le
    · rw [hpoly_coeff]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hm
      · rw [hvL k hk]
      · rfl

/-- Adapted from `ZilberPinkLowDim.Sec9Proofs.SmallHeightParts.smallheight_proof` (`Sec9SmallHeight`). -/
theorem smallheight_core (G : ProdModule Fq Kb) (hq : Fintype.card Fq = p ^ w)
    (hU : UltraSetting U M) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (t₀ : Kb) (ht₀ : IsSeparating Fq K t₀) (D : HasseStr ℤ (Ksep K))
    (hD : D.IsTaylor (algebraMap K (Ksep K) ⟨t₀, ht₀.1⟩))
    (Zc : Fin G.cd.ℓ → ℤ → Kb) (hZc : ∀ lam, IsAdmissibleSeries (G.cd.ψ lam) K (Zc lam))
    (x : Fin G.n → Kst (Kb := Kb) U)
    (hxh : ∀ j, hgt (Fq := Fq) U M (x j) < ⊤)
    (Y : Fin G.n → Kst (Kb := Kb) U) (c : Fin G.n → ℕ → Kst (Kb := Kb) U)
    (hTr : MovingDefs.TruncMLCore p w U M G K D Zc x Y c)
    (t d₀ : ℕ) (α : Fin t → (Fin G.n →₀ ℕ)) (hα : ∀ k, (α k).degree ≤ d₀)
    (hαinj : Function.Injective α)
    (a : Fin t → Kst (Kb := Kb) U)
    (ha : ∀ k, a k ∈ upowOf U (Ksep K : Set Kb) ∧ hgt (Fq := Fq) U M (a k) = 0) (ha0 : a ≠ 0)
    (hrel : ∑ k, a k * ∏ j, x j ^ (α k j) = 0)
    (hE : MovingDefs.EntryBound p w U M G K D Zc x Y c d₀ a)
    (num : (Fin G.n ⊕ Fin t →₀ ℕ) → ℕ) (hnum : Function.Injective num) :
    ∃ B' : ℝ, ∀ (N : ℕ) (σ : Kb ≃ₐ[K] Kb), IsWeilDeg Fq σ 0 →
      ∀ σL : frakL U K D ≃+* frakL U K D, IsSigmaExt U K D σ σL →
      ∀ e ∈ echelonCoords U (frakL U K D) num
          (MvPolynomial.map (σL : frakL U K D →+* frakL U K D) ''
            (idealW U (frakL U K D) (d₀ + 1)
              (fun j => x j - uTrunc p w U G (AlgEquiv.refl : Kb ≃ₐ[K] Kb) (fun j => Zc (G.cd.cls j)) c Y j N) a)),
        hgt (Fq := Fq) U M e ≤
          ENNReal.ofReal (B' * ((N : ℝ) + 1) ^ (3 * (d₀ + 1)) * (Fintype.card Fq : ℝ) ^ (-(N : ℤ))) := by
  classical
  obtain ⟨B₁, hB₁0, hspan⟩ := cstar_span_core p w U M hq hU G hG hmax K hK t₀ ht₀ D hD Zc hZc
    x hxh Y c hTr t d₀ α hα hαinj a ha ha0 hrel hE
  obtain ⟨C, hC0, hech⟩ := echelon_height (Kb := Kb) (Fq := Fq) U M hU.2.1 (Fin G.n ⊕ Fin t) (d₀ + 1)
  refine ⟨C * (B₁ * B₁), fun N σ _ σL hσL e he => ?_⟩
  obtain ⟨l, β, Sp, hβ, hl, hSp, hcoef⟩ := hspan N
  set I := idealW U (frakL U K D) (d₀ + 1)
    (fun j => x j - uTrunc p w U G (AlgEquiv.refl : Kb ≃ₐ[K] Kb) (fun j => Zc (G.cd.cls j)) c Y j N) a
    with hI
  set qN : ℝ := (Fintype.card Fq : ℝ) ^ (-(N : ℤ)) with hqN
  have hqN0 : 0 ≤ qN := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  set bnd : ℝ := B₁ * ((N : ℝ) + 1) ^ (2 * (d₀ + 1)) * qN with hbnd
  have hbnd0 : 0 ≤ bnd := by positivity
  -- the spanning family of `σ I_N`
  let Sp' : Finset (MvPolynomial (Fin G.n ⊕ Fin t) (frakL U K D)) :=
    Sp.image (MvPolynomial.map (σL : frakL U K D →+* frakL U K D))
  have hSp' : Submodule.span (frakL U K D)
      (Sp' : Set (MvPolynomial (Fin G.n ⊕ Fin t) (frakL U K D))) =
      Submodule.span (frakL U K D)
        (MvPolynomial.map (σL : frakL U K D →+* frakL U K D) ''
          (I : Set (MvPolynomial (Fin G.n ⊕ Fin t) (frakL U K D)))) := by
    rw [← hSp, span_map_image]
    simp [Sp']
  have hdeg : ∀ P ∈ MvPolynomial.map (σL : frakL U K D →+* frakL U K D) ''
      (I : Set (MvPolynomial (Fin G.n ⊕ Fin t) (frakL U K D))),
      P.totalDegree ≤ d₀ + 1 := by
    rintro _ ⟨P, hP, rfl⟩
    exact (MvPolynomial.totalDegree_le_of_support_subset (MvPolynomial.support_map_subset _ _)).trans
      ((MvPolynomial.mem_restrictTotalDegree _ _ _).1 hP.1)
  have hcoef' : ∀ P ∈ Sp', ∀ m, hgt (Fq := Fq) U M
      ((P.coeff m : frakL U K D) : Kst (Kb := Kb) U) ≤ ENNReal.ofReal ((l : ℝ) * bnd) := by
    intro P' hP' m
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hP'
    obtain ⟨b, hb, hPm⟩ := hcoef P hP m
    rw [MvPolynomial.coeff_map]
    refine (hgt_sigmaL_le U M hU K D σ σL hσL b (fun i => (hb i).1) β hβ _ hPm).trans ?_
    refine (Finset.sum_le_sum fun i _ => (hb i).2).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have := hech (frakL U K D) num hnum _ Sp' ((l : ℝ) * bnd) (mul_nonneg (Nat.cast_nonneg _) hbnd0)
    hdeg hSp' hcoef' e he
  refine this.trans (ENNReal.ofReal_le_ofReal ?_)
  -- `C l B₁ (N+1)^{2d'} q^{-N} ≤ C B₁² (N+1)^{3d'} q^{-N}`
  have hl' : (l : ℝ) * bnd ≤ B₁ * B₁ * ((N : ℝ) + 1) ^ (3 * (d₀ + 1)) * qN := by
    have h1 := mul_le_mul_of_nonneg_right hl hbnd0
    refine h1.trans (le_of_eq ?_)
    rw [hbnd, show 3 * (d₀ + 1) = (d₀ + 1) + 2 * (d₀ + 1) by ring, pow_add]
    ring
  calc C * ((l : ℝ) * bnd) ≤ C * (B₁ * B₁ * ((N : ℝ) + 1) ^ (3 * (d₀ + 1)) * qN) :=
        mul_le_mul_of_nonneg_left hl' hC0
    _ = C * (B₁ * B₁) * ((N : ℝ) + 1) ^ (3 * (d₀ + 1)) * qN := by ring

end

end ZilberPinkCurves.MovingSmall
