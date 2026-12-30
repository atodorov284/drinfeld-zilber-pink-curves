module

public import DrinfeldZilberPinkCurves.Infra.IndepRel
public import DrinfeldZilberPinkLowDim.Proofs.Sec9Algind
public import DrinfeldZilberPinkLowDim.Proofs.Sec9HasseHeight
public import DrinfeldZilberPinkLowDim.Proofs.Sec9HasseC
public import DrinfeldZilberPinkLowDim.Proofs.Sec9HasseB
public import DrinfeldZilberPinkLowDim.Proofs.Sec9DetKernel
public import DrinfeldZilberPinkLowDim.Proofs.Sec9CstarSpan

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# The Hasse-derivative Cramer step of `prop:indep` (`cramer_cstar`, leaf I-INDEP)

Manuscript: release v0.1.0, proof of Proposition 6.5 (`main.tex` l. 354-356), with [LD, Lemmas
9.4(b), 9.4(c), 9.5(a)] (`hasse_b_proof_gen`, `hasse_c_proof`, `hasseheight_a_proof`).

* `exists_rows_det_ne_zero`: `n` linearly independent sequences have an invertible `n × n` minor.
* `hgt_Dst_le`: `𝔥(D^{(ν)} E) ≤ 𝔥(E)` for `E ∈ K^*` with poles in a fixed finite set.
* `cramer_indep`: for `κ`-independent `β'`, the `C^*`-coordinates of `E = ∑ c'_μ β'_μ` satisfy
  `𝔥(c'_μ) ≤ b' 𝔥(E)`.
* `cramer_cstar`: the general case (reduction to an `𝔽̄_q`-basis, `σ` fixes `𝔽̄_q`).

Author: `kummer-opus` (2026-12-30).
-/

universe v w

namespace ZilberPinkCurves.Indep

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5 ZilberPinkLowDim.Sec9Draft Filter
open scoped ENNReal Topology

noncomputable section

/-- `n` linearly independent sequences have an invertible `n × n` minor. -/
theorem exists_rows_det_ne_zero {F : Type*} [Field F] {n : ℕ} (v : Fin n → ℕ → F)
    (hv : LinearIndependent F v) : ∃ a : Fin n → ℕ, (Matrix.of fun i j => v j (a i)).det ≠ 0 := by
  classical
  let row : ℕ → (Fin n → F) := fun m j => v j m
  have hspan : Submodule.span F (Set.range row) = ⊤ := by
    by_contra h
    obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    have hzero : ∑ j, f (Pi.single j 1) • v j = 0 := by
      funext m
      have hm := hle (Submodule.subset_span ⟨m, rfl⟩)
      rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at hm
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [row, smul_eq_mul]
      rw [mul_comm]
      congr 2
      funext i
      simp [Pi.single_apply, eq_comm]
    have hc := (Fintype.linearIndependent_iff.1 hv) _ hzero
    apply hf0
    refine LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_
    simpa using hc j
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' F row
  let bκ : Module.Basis κ F (Fin n → F) := Module.Basis.mk hli (by rw [hsp, hspan])
  let e : κ ≃ Fin n := bκ.indexEquiv (Pi.basisFun F (Fin n))
  refine ⟨a ∘ e.symm, ?_⟩
  have hrows : LinearIndependent F (Matrix.of fun i j => v j ((a ∘ e.symm) i)) :=
    hli.comp e.symm e.symm.injective
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Matrix.det_isEmpty]
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 hrows)).ne_zero

section Hgt

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (U : Ultrafilter ℕ) (M : ℕ → ℝ)

local notation "hS" => ZilberPink.Infra.FFHeight.stdHeight Fq Kb

theorem dg_eq_alg (c : Kb) : dg U c = algebraMap Kb (Kst (Kb := Kb) U) c := rfl

/-- `seqHt b ≤ seqHt a` when `h(b_n) ≤ h(a_n) + C` for `U`-most `n`. -/
theorem seqHt_le_of_eventually (hU : UltraSetting U M) {a b : ℕ → Kb} (C : ℝ)
    (h : ∀ᶠ n in (U : Filter ℕ), hS (b n) ≤ hS (a n) + C) :
    seqHt hS M U b ≤ seqHt hS M U a := by
  classical
  set b' : ℕ → Kb := fun n => if hS (b n) ≤ hS (a n) + C then b n else a n with hb'
  have hbb : ∀ᶠ n in (U : Filter ℕ), b n = b' n := by
    filter_upwards [h] with n hn
    simp only [hb', if_pos hn]
  rw [seqHt_congr hS M U hbb]
  have := Sec9Wiring.seqHt_le_of_le (Fq := Fq) U M hU (a := a) (b := b') (C := max C 0)
    zero_le_one zero_le_one (fun n => by
      simp only [one_mul, hb']
      split_ifs with hn
      · exact hn.trans (add_le_add le_rfl (le_max_left _ _))
      · exact le_add_of_nonneg_right (le_max_right _ _))
  simpa using this

/-- **`𝔥(D^{(ν)} E) ≤ 𝔥(E)`** for `E ∈ K^*` with poles in a fixed finite set ([LD, Lemma 9.5(a)],
`M_n → ∞`). -/
theorem hgt_Dst_le (hU : UltraSetting U M) (K : IntermediateField (RatFunc Fq) Kb)
    (hKf : FiniteDimensional (RatFunc Fq) K) (t₀ : Kb) (ht₀ : IsSeparating Fq K t₀)
    (D : HasseStr ℤ (Ksep K)) (hD : D.IsTaylor (algebraMap K (Ksep K) ⟨t₀, ht₀.1⟩))
    (S : Finset (ValuationSubring K)) (ν : ℕ) (E : Kst (Kb := Kb) U)
    (hE : E ∈ upowOf U {y : Kb | ∃ hy : y ∈ K, PolesIn K S ⟨y, hy⟩}) :
    frakH hS M U (Sec9Proofs.DetKernel.Dst U K D ν E) ≤ frakH hS M U E := by
  obtain ⟨e, rfl, he⟩ := hE
  obtain ⟨C, hC⟩ := Sec9Proofs.hasseheight_a_proof K t₀ ht₀ hKf D hD S ν
  rw [Sec9Proofs.DetKernel.Dst_mk, frakH_mk, frakH_mk]
  refine seqHt_le_of_eventually U M hU C ?_
  filter_upwards [he] with n hn
  obtain ⟨hy, hP⟩ := hn
  have := hC ⟨e n, hy⟩ hP
  have hsep : e n ∈ Ksep K := IntermediateField.algebraMap_mem (Ksep K) (⟨e n, hy⟩ : K)
  have heq : hasseKb K D ν (e n) =
      ((D.hasse ν (algebraMap K (Ksep K) ⟨e n, hy⟩) : Ksep K) : Kb) := by
    unfold hasseKb
    rw [dif_pos hsep]
    rfl
  rw [heq]
  exact this

/-- **Cramer for `κ`-independent `β'`** (paper l. 355-356): the `C^*`-coordinates of
`E = ∑_μ c'_μ β'_μ ∈ K^*` (poles in `S`) satisfy `𝔥(c'_μ) ≤ b' 𝔥(E)`. -/
theorem cramer_indep (hU : UltraSetting U M) (K : IntermediateField (RatFunc Fq) Kb)
    (hKf : FiniteDimensional (RatFunc Fq) K) (t₀ : Kb) (ht₀ : IsSeparating Fq K t₀)
    (D : HasseStr ℤ (Ksep K)) (hD : D.IsTaylor (algebraMap K (Ksep K) ⟨t₀, ht₀.1⟩))
    (S : Finset (ValuationSubring K)) {b : ℕ} (β : Fin b → Ksep K)
    (hβ : LinearIndependent D.constField β) (c : Fin b → Kst (Kb := Kb) U)
    (hc : ∀ μ, c μ ∈ Cstar U K D)
    (hE : ∑ μ, c μ * dg U (β μ : Kb) ∈ upowOf U {y : Kb | ∃ hy : y ∈ K, PolesIn K S ⟨y, hy⟩})
    (μ : Fin b) :
    frakH hS M U (c μ) ≤ (b : ℝ≥0∞) * frakH hS M U (∑ μ, c μ * dg U (β μ : Kb)) := by
  classical
  have hM := hU.2.1
  set E := ∑ μ, c μ * dg U (β μ : Kb) with hEdef
  have hli := Sec9Proofs.hasse_c_proof K t₀ ht₀ D hD β hβ
  obtain ⟨a, ha⟩ := exists_rows_det_ne_zero _ hli
  set A : Matrix (Fin b) (Fin b) (Ksep K) := Matrix.of fun i j => D.hasse (a i) (β j) with hA
  let φ : Ksep K →+* Kst (Kb := Kb) U :=
    (algebraMap Kb (Kst (Kb := Kb) U)).comp (Ksep K).val.toRingHom
  have hφ0 : ∀ x, frakH hS M U (φ x) = 0 := fun x =>
    Sec9RowsStable.algebraMap_mem_F0 (Fq := Fq) U M hU _
  have hSst : ∀ j, c j * dg U (β j : Kb) ∈ Sec9Proofs.DetKernel.Sst U K := fun j =>
    Subfield.mul_mem _ (Sec9Proofs.DetKernel.cstar_sub_Sst U K D _ (hc j))
      (Sec9Proofs.CstarSpan.dg_mem_Sst U K _ (β j).2)
  set v : Fin b → Kst (Kb := Kb) U := fun i => Sec9Proofs.DetKernel.Dst U K D (a i) E with hv
  have hvA : v = (A.map φ).mulVec c := by
    funext i
    simp only [hv, hEdef]
    rw [Sec9Proofs.DetKernel.Dst_sum U K D _ _ _ fun j _ => hSst j]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hA, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Sec9Proofs.DetKernel.Dst_cstar_mul U K D _ (hc j)
      (Sec9Proofs.CstarSpan.dg_mem_Sst U K _ (β j).2)]
    have : Sec9Proofs.DetKernel.Dst U K D (a i) (dg U (β j : Kb)) = φ (D.hasse (a i) (β j)) := by
      show Sec9Proofs.DetKernel.Dst U K D (a i) (Ultraproduct.mk U _ fun _ => (β j : Kb)) = _
      rw [Sec9Proofs.DetKernel.Dst_mk]
      unfold hasseKb
      rw [dif_pos (β j).2]
      rfl
    rw [this, mul_comm]
  set B := A⁻¹ with hB
  have hBA : B.map φ * A.map φ = 1 := by
    rw [← Matrix.map_mul, hB, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 ha), Matrix.map_one φ
      (map_zero φ) (map_one φ)]
  have hcv : c = (B.map φ).mulVec v := by
    rw [hvA, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
  rw [hcv]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  refine (Sec9Proofs.TruncMLParts.hgt_sum_le (Fq := Fq) hM _ _).trans ?_
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin b)),
      hgt (Fq := Fq) U M (φ (B μ i) * v i) ≤ frakH hS M U E := by
    intro i _
    refine (Sec9Proofs.frakH_mul_le (Fq := Fq) U M hM _ _).trans ?_
    rw [hφ0, zero_add]
    exact hgt_Dst_le U M hU K hKf t₀ ht₀ D hD S (a i) E hE
  refine (Finset.sum_le_sum hle).trans (le_of_eq ?_)
  simp

/-- **The Hasse-derivative Cramer step** (paper l. 354-356). For `E = ∑_ν c_ν β_ν ∈ K^*` with poles
in `S`, `c_ν ∈ C^*`, `β_ν ∈ K^sep` and `σ` of Weil degree `0`,
`𝔥(∑_ν c_ν σ(β_ν)) ≤ b^2 𝔥(E)`. -/
theorem cramer_cstar (hU : UltraSetting U M) (K : IntermediateField (RatFunc Fq) Kb)
    (hKf : FiniteDimensional (RatFunc Fq) K) (t₀ : Kb) (ht₀ : IsSeparating Fq K t₀)
    (D : HasseStr ℤ (Ksep K)) (hD : D.IsTaylor (algebraMap K (Ksep K) ⟨t₀, ht₀.1⟩))
    (S : Finset (ValuationSubring K)) (σ : Kb ≃ₐ[K] Kb) (hσ : IsWeilDeg Fq σ 0)
    {b : ℕ} (β : Fin b → Kb) (hβ : ∀ ν, β ν ∈ Ksep K) (c : Fin b → Kst (Kb := Kb) U)
    (hc : ∀ ν, c ν ∈ Cstar U K D)
    (hE : ∑ ν, c ν * dg U (β ν) ∈ upowOf U {y : Kb | ∃ hy : y ∈ K, PolesIn K S ⟨y, hy⟩}) :
    frakH hS M U (∑ ν, c ν * dg U (σ (β ν))) ≤
      (b : ℝ≥0∞) ^ 2 * frakH hS M U (∑ ν, c ν * dg U (β ν)) := by
  classical
  have hM := hU.2.1
  let β₀ : Fin b → Ksep K := fun ν => ⟨β ν, hβ ν⟩
  obtain ⟨ι', a, ha, hsp, hli⟩ := exists_linearIndependent' D.constField β₀
  haveI : Finite ι' := Finite.of_injective a ha
  letI : Fintype ι' := Fintype.ofFinite ι'
  set b' := Fintype.card ι' with hb'
  have hbb : b' ≤ b := by simpa using Fintype.card_le_of_injective a ha
  let e : ι' ≃ Fin b' := Fintype.equivFin ι'
  let β' : Fin b' → Ksep K := fun μ => β₀ (a (e.symm μ))
  have hli' : LinearIndependent D.constField β' := hli.comp e.symm e.symm.injective
  have hsp' : ∀ ν, β₀ ν ∈ Submodule.span D.constField (Set.range β') := by
    intro ν
    have h1 : Set.range β' = Set.range (β₀ ∘ a) := by
      ext y
      constructor
      · rintro ⟨μ, rfl⟩; exact ⟨e.symm μ, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨e i, by simp [β']⟩
    rw [h1, hsp]
    exact Submodule.subset_span ⟨ν, rfl⟩
  choose r hr using fun ν => (Submodule.mem_span_range_iff_exists_fun D.constField).1 (hsp' ν)
  -- the new coordinates
  set c' : Fin b' → Kst (Kb := Kb) U := fun μ => ∑ ν, c ν * dg U (((r ν μ : Ksep K)) : Kb)
    with hc'
  have hκ : ∀ x : D.constField, dg U (((x : Ksep K)) : Kb) ∈ Cstar U K D := by
    intro x
    refine Sec9Proofs.DetKernel.mem_cstar_of U K D _
      (Sec9Proofs.CstarSpan.dg_mem_Sst U K _ (x : Ksep K).2) fun ν hν => ?_
    show Sec9Proofs.DetKernel.Dst U K D ν (Ultraproduct.mk U _ fun _ => ((x : Ksep K) : Kb)) = 0
    rw [Sec9Proofs.DetKernel.Dst_mk, Ultraproduct.mk_eq_zero_iff]
    refine Eventually.of_forall fun _ => ?_
    unfold hasseKb
    rw [dif_pos (x : Ksep K).2]
    have := (HasseStr.mem_constField_iff D (x : Ksep K)).1 x.2 ν hν
    simp only [Subtype.coe_eta, this, ZeroMemClass.coe_zero]
  have hc'C : ∀ μ, c' μ ∈ Cstar U K D := by
    intro μ
    show c' μ ∈ Sec9Proofs.CstarBasis.cF U K D
    exact Subfield.sum_mem _ fun ν _ => Subfield.mul_mem _ (hc ν) (hκ _)
  have hσκ : ∀ x : D.constField, σ ((x : Ksep K) : Kb) = ((x : Ksep K) : Kb) := by
    intro x
    obtain ⟨j, hj, hjx⟩ := (Sec9Proofs.hasse_b_proof_gen K t₀ ht₀ D hD (x : Ksep K)).1 x.2
    rw [hσ _ ⟨j, hj, hjx⟩, Sec9RowsStable.twistPow_zero]
  have hβexp : ∀ ν, β ν = ∑ μ, ((r ν μ : Ksep K) : Kb) * ((β' μ : Ksep K) : Kb) := by
    intro ν
    have := congrArg (fun z : Ksep K => (z : Kb)) (hr ν)
    simp only [β₀] at this
    rw [← this, IntermediateField.coe_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Subfield.smul_def, smul_eq_mul, IntermediateField.coe_mul]
  have hrewrite : ∀ τ : Kb →+* Kb, (∀ x : D.constField, τ ((x : Ksep K) : Kb) = ((x : Ksep K) : Kb)) →
      ∑ ν, c ν * dg U (τ (β ν)) = ∑ μ, c' μ * dg U (τ ((β' μ : Ksep K) : Kb)) := by
    intro τ hτ
    simp only [dg_eq_alg]
    simp only [hc', dg_eq_alg, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [hβexp ν, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_mul, map_mul, hτ]
    ring
  have hE' := hrewrite (RingHom.id Kb) (fun _ => rfl)
  have hσE := hrewrite (σ : Kb →+* Kb) hσκ
  simp only [RingHom.id_apply] at hE'
  rw [show (∑ ν, c ν * dg U (σ (β ν))) = ∑ ν, c ν * dg U ((σ : Kb →+* Kb) (β ν)) from rfl, hσE,
    hE']
  rw [hE'] at hE
  have hcoord := fun μ => cramer_indep U M hU K hKf t₀ ht₀ D hD S β' hli' c' hc'C hE μ
  refine (Sec9Proofs.TruncMLParts.hgt_sum_le (Fq := Fq) hM _ _).trans ?_
  have hle : ∀ μ ∈ (Finset.univ : Finset (Fin b')),
      hgt (Fq := Fq) U M (c' μ * dg U ((σ : Kb →+* Kb) ((β' μ : Ksep K) : Kb))) ≤
        (b' : ℝ≥0∞) * frakH hS M U (∑ μ, c' μ * dg U ((β' μ : Ksep K) : Kb)) := by
    intro μ _
    refine (Sec9Proofs.frakH_mul_le (Fq := Fq) U M hM _ _).trans ?_
    rw [show frakH hS M U (dg U ((σ : Kb →+* Kb) ((β' μ : Ksep K) : Kb))) = 0 from
      Sec9RowsStable.algebraMap_mem_F0 (Fq := Fq) U M hU _, add_zero]
    exact hcoord μ
  refine (Finset.sum_le_sum hle).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  have : (b' : ℝ≥0∞) ≤ b := by exact_mod_cast hbb
  calc (b' : ℝ≥0∞) * b' ≤ b * b := mul_le_mul' this this
    _ = (b : ℝ≥0∞) ^ 2 := (sq _).symm

end Hgt

end

end ZilberPinkCurves.Indep
