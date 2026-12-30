module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkCurves.Infra.Stmts
public import DrinfeldZilberPinkLowDim.Infra.SkewMap
public import DrinfeldZilberPinkLowDim.Infra.SkewDivision
public import DrinfeldZilberPinkLowDim.Infra.SkewSubring
public import DrinfeldZilberPinkLowDim.Infra.ThetaFacts
public import DrinfeldZilberPinkLowDim.Proofs.Sec9RowsStable
public import DrinfeldZilberPinkLowDim.Proofs.Sec9UniformizerFrozen
public import DrinfeldZilberPinkLowDim.Proofs.Sec9StabilizerLimit
public import DrinfeldZilberPinkLowDim.Proofs.Sec9TruncML

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Relations over `k̄((τ_0^{-1}))` for `prop:indep` (leaf I-INDEP)

Sections 1-2 of the proof of `prop:indep` (`Proofs/Indep.lean`): minimal-support relations
(`exists_min_rel`), the diagonal map `dgL : 𝒟 → 𝕃`, the relation predicate `Rel`, its module and
Galois stability, the fixed field `K^perf`. Sorry-free. Author: `kummer-opus` (2026-12-30).
-/

universe v w

namespace ZilberPinkCurves.Indep

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5 ZilberPinkLowDim.Sec9Draft Filter
open scoped ENNReal Topology

noncomputable section

/-! ## 1. Minimal-support relations in a division ring (pure algebra) -/

section MinRel

variable {D : Type*} [DivisionRing D] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Minimal-support relation.** For a set of rows closed under subtraction and left
multiplication, a nonzero member gives a member `R` with `R i = 1` such that every member supported
in `supp R` with `i`-entry `0` is `0`. (Replaces the reduced echelon basis of the paper.) -/
theorem exists_min_rel (Rel : (ι → D) → Prop)
    (hsub : ∀ R S, Rel R → Rel S → Rel (R - S))
    (hsmul : ∀ (c : D) R, Rel R → Rel (fun l => c * R l))
    (R₀ : ι → D) (hR₀ : Rel R₀) (hne : R₀ ≠ 0) :
    ∃ (R : ι → D) (i : ι), Rel R ∧ R i = 1 ∧
      ∀ S, Rel S → (∀ l, R l = 0 → S l = 0) → S i = 0 → S = 0 := by
  classical
  let supp : (ι → D) → Finset ι := fun R => Finset.univ.filter fun l => R l ≠ 0
  let P : ℕ → Prop := fun k => ∃ R, Rel R ∧ R ≠ 0 ∧ (supp R).card = k
  have hP : ∃ k, P k := ⟨_, R₀, hR₀, hne, rfl⟩
  obtain ⟨R₁, hR₁, hR₁0, hcard⟩ := Nat.find_spec hP
  have hmin : ∀ S, Rel S → S ≠ 0 → (supp R₁).card ≤ (supp S).card := by
    intro S hS hS0
    rw [hcard]
    exact Nat.find_min' hP ⟨S, hS, hS0, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, R₁ i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hR₁0 (funext h)
  refine ⟨fun l => (R₁ i)⁻¹ * R₁ l, i, hsmul _ _ hR₁, inv_mul_cancel₀ hi, ?_⟩
  intro S hS hsuppS hSi
  by_contra hS0
  have hsub' : supp S ⊆ supp R₁ := by
    intro l hl
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    intro h
    exact hl (hsuppS l (by simp [h]))
  have hiS : i ∉ supp S := by simp [supp, hSi]
  have hiR : i ∈ supp R₁ := by simp [supp, hi]
  have hlt : (supp S).card < (supp R₁).card :=
    Finset.card_lt_card ⟨hsub', fun h => hiS (h hiR)⟩
  exact absurd (hmin S hS hS0) (not_le.2 hlt)

end MinRel


/-! ## 2. Relations over `k̄((τ_0^{-1}))` -/

section Rel

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (p : ℕ) [Fact p.Prime] [CharP Kb p] [PerfectRing Kb p] (U : Ultrafilter ℕ)

theorem algebraMap_frob (c : Kb) :
    algebraMap Kb (Kst (Kb := Kb) U) ((frobeniusEquiv Kb p : RingAut Kb) c) =
      (frobeniusEquiv (Kst (Kb := Kb) U) p : RingAut (Kst (Kb := Kb) U))
        (algebraMap Kb (Kst (Kb := Kb) U) c) := by
  show algebraMap Kb (Kst (Kb := Kb) U) (frobeniusEquiv Kb p c) =
    frobeniusEquiv (Kst (Kb := Kb) U) p (algebraMap Kb (Kst (Kb := Kb) U) c)
  rw [frobeniusEquiv_apply, frobeniusEquiv_apply, frobenius_def, frobenius_def, map_pow]

/-- The diagonal embedding `𝒟 = k̄((τ_0^{-1})) → 𝕃` (coefficientwise `dg`). -/
def dgL : LF p Kb →+* LL p U (Kb := Kb) :=
  SkewLaurent.mapC _ _ (algebraMap Kb (Kst (Kb := Kb) U)) (algebraMap_frob p U)

@[simp] theorem dgL_coeff (f : LF p Kb) (k : ℤ) :
    (dgL p U f).coeff k = algebraMap Kb (Kst (Kb := Kb) U) (f.coeff k) := rfl

/-- The coefficientwise action of `σ ∈ Aut(k̄/K)` on `𝒟`. -/
def galC {K : IntermediateField (RatFunc Fq) Kb} (σ : Kb ≃ₐ[K] Kb) : LF p Kb →+* LF p Kb :=
  SkewLaurent.mapCoeff σ.toRingEquiv (fun a => by
    show σ (frobeniusEquiv Kb p a) = frobeniusEquiv Kb p (σ a)
    rw [frobeniusEquiv_apply, frobeniusEquiv_apply, frobenius_def, frobenius_def, map_pow])

@[simp] theorem galC_coeff {K : IntermediateField (RatFunc Fq) Kb} (σ : Kb ≃ₐ[K] Kb)
    (f : LF p Kb) (k : ℤ) : (galC p σ f).coeff k = σ (f.coeff k) := rfl

theorem skewOf_zero' {K : Type*} [CommRing K] {s : RingAut K} :
    (skewOf (0 : ℤ → K) : SkewLaurent s) = 0 := by
  unfold skewOf
  split_ifs
  · rfl
  · rfl

theorem embedL_zero (w : ℕ) : embedL p w Kb (0 : Lk (Kb := Kb) p w) = 0 := by
  unfold embedL
  have : (fun n : ℤ => if (w : ℤ) ∣ n then algebraMap Kb Kb ((0 : Lk (Kb := Kb) p w).coeff (n / w))
      else 0) = 0 := by
    funext n
    split_ifs <;> rfl
  rw [this, skewOf_zero']

variable (Fq) in
/-- `R[x] = 0` in `\widehat{𝓜}` for a row `R` over `𝒟`. -/
def Rel (M : ℕ → ℝ) {ι : Type*} [Fintype ι] (x : ι → Kst (Kb := Kb) U) (R : ι → LF p Kb) : Prop :=
  IsZeroInCompl (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U (fun l => dgL p U (R l)) x

/-- Rows with coefficients in the diagonal `k̄` come from `𝒟`. -/
theorem exists_dgL_preimage (R : LL p U (Kb := Kb)) (hR : IsInDL p U R) :
    ∃ R' : LF p Kb, dgL p U R' = R := by
  choose c hc using hR
  have hinj : Function.Injective (algebraMap Kb (Kst (Kb := Kb) U)) :=
    (algebraMap Kb (Kst (Kb := Kb) U)).injective
  obtain ⟨B, hB⟩ := R.bdd
  refine ⟨⟨c, B, fun k hk => hinj ?_⟩, ?_⟩
  · rw [map_zero]
    have := hc k
    rw [hB k hk] at this
    exact this.symm
  · ext k
    rw [dgL_coeff, hc k]
    rfl

/-- `ℛ` is closed under subtraction (`\widehat{𝓜}` is an additive group). -/
theorem rel_sub (M : ℕ → ℝ) (hU : UltraSetting U M) {ι : Type*} [Fintype ι]
    (x : ι → Kst (Kb := Kb) U) (R S : ι → LF p Kb) (hR : Rel Fq p U M x R)
    (hS : Rel Fq p U M x S) : Rel Fq p U M x (R - S) := by
  unfold Rel IsZeroInCompl at *
  have key : ∀ N, ∑ l, truncApply (dgL p U ((R - S) l)) N (x l) =
      ∑ l, truncApply (dgL p U (R l)) N (x l) - ∑ l, truncApply (dgL p U (S l)) N (x l) := by
    intro N
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Pi.sub_apply, map_sub, Sec9StabLimit.truncApply_sub]
  have hsum := hR.add hS
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun N => zero_le)
    (fun N => ?_)
  rw [key]
  exact Sec9Proofs.TruncMLParts.hgt_sub_le (Fq := Fq) hU.2.1 _ _

/-- `ℛ` is a left `𝒟`-module (`\widehat{𝓜}` is a left `𝕃`-module, [LD, Section 9.3];
`Sec9RowsStable.isZero_smul`). -/
theorem rel_smul (M : ℕ → ℝ) (hU : UltraSetting U M) {ι : Type*} [Fintype ι]
    (x : ι → Kst (Kb := Kb) U) (hxh : ∀ l, hgt (Fq := Fq) U M (x l) < ⊤) (c : LF p Kb)
    (R : ι → LF p Kb) (hR : Rel Fq p U M x R) : Rel Fq p U M x (fun l => c * R l) := by
  classical
  have hdg : ∀ f : LF p Kb, dgL p U f ∈ Sec9RowsStable.L0 Fq p U M hU := fun f k =>
    Sec9RowsStable.algebraMap_mem_F0 (Fq := Fq) U M hU _
  let e := Fintype.equivFin ι
  have hiff : ∀ T : ι → LF p Kb, Rel Fq p U M x T ↔
      IsZeroInCompletion (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U
        (fun j => dgL p U (T (e.symm j))) (fun j => x (e.symm j)) := by
    intro T
    unfold Rel IsZeroInCompl IsZeroInCompletion truncApplyRow
    have : ∀ N, ∑ j, truncApply (dgL p U (T (e.symm j))) N (x (e.symm j)) =
        ∑ l, truncApply (dgL p U (T l)) N (x l) := fun N =>
      Equiv.sum_comp e.symm (fun l => truncApply (dgL p U (T l)) N (x l))
    simp only [this]
  rw [hiff] at hR ⊢
  have := Sec9RowsStable.isZero_smul p U M hU (dgL p U c) (hdg c) (fun j => dgL p U (R (e.symm j)))
    (fun j => hdg _) (fun j => x (e.symm j)) (fun j => hxh _) hR
  simpa only [map_mul] using this

/-- The coefficientwise action of a ring automorphism of `k̄` on `𝒦`. -/
def galU (σ : Kb ≃+* Kb) : Kst (Kb := Kb) U →+* Kst (Kb := Kb) U :=
  Ideal.Quotient.lift _ ((WeakZilberPink.Ultraproduct.mk U (fun _ : ℕ => Kb)).comp
    (Pi.ringHom fun i => (σ : Kb →+* Kb).comp (Pi.evalRingHom (fun _ : ℕ => Kb) i))) (by
      intro a ha
      rw [RingHom.comp_apply, WeakZilberPink.Ultraproduct.mk_eq_zero_iff]
      have ha' : ∀ᶠ i in (U : Filter ℕ), a i = 0 :=
        (WeakZilberPink.mem_eventuallyZeroIdeal U _).1 ha
      filter_upwards [ha'] with i hi
      show σ (a i) = 0
      rw [hi, map_zero])

theorem galU_mk (σ : Kb ≃+* Kb) (a : ℕ → Kb) :
    galU U σ (WeakZilberPink.Ultraproduct.mk U _ a) =
      WeakZilberPink.Ultraproduct.mk U _ (fun i => σ (a i)) := rfl

theorem galU_algebraMap (σ : Kb ≃+* Kb) (c : Kb) :
    galU U σ (algebraMap Kb (Kst (Kb := Kb) U) c) = algebraMap Kb (Kst (Kb := Kb) U) (σ c) := by
  rw [WeakZilberPink.Ultraproduct.algebraMap_eq, WeakZilberPink.Ultraproduct.algebraMap_eq,
    galU_mk]
  rfl

theorem galU_frob (σ : Kb ≃+* Kb) (y : Kst (Kb := Kb) U) :
    galU U σ ((frobeniusEquiv (Kst (Kb := Kb) U) p : RingAut (Kst (Kb := Kb) U)) y) =
      (frobeniusEquiv (Kst (Kb := Kb) U) p : RingAut (Kst (Kb := Kb) U)) (galU U σ y) := by
  show galU U σ (frobeniusEquiv (Kst (Kb := Kb) U) p y) =
    frobeniusEquiv (Kst (Kb := Kb) U) p (galU U σ y)
  rw [frobeniusEquiv_apply, frobeniusEquiv_apply, frobenius_def, frobenius_def, map_pow]

theorem stdHeight_galois (σ : Kb ≃ₐ[RatFunc Fq] Kb) (y : Kb) :
    ZilberPink.Infra.FFHeight.stdHeight Fq Kb (σ y) =
      ZilberPink.Infra.FFHeight.stdHeight Fq Kb y := by
  letI : Algebra Fq Kb := ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  haveI : IsScalarTower Fq (RatFunc Fq) Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [ZilberPink.Infra.FFHeight.stdHeight_eq, ZilberPink.Infra.FFHeight.stdHeight_eq]
  exact ZilberPink.Infra.FFHeight.absLogHeight_algEquiv _ _ _ σ y

theorem frakH_galU (M : ℕ → ℝ) (σ : Kb ≃ₐ[RatFunc Fq] Kb) (y : Kst (Kb := Kb) U) :
    frakH (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U (galU U σ.toRingEquiv y) =
      frakH (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U y := by
  obtain ⟨a, rfl⟩ := WeakZilberPink.Ultraproduct.mk_surjective (U := U) (K := fun _ : ℕ => Kb) y
  rw [galU_mk, frakH_mk, frakH_mk]
  unfold seqHt
  congr 1
  funext n
  exact congrArg (fun t => ENNReal.ofReal (t / M n)) (stdHeight_galois σ (a n))

/-- **Galois stability of `ℛ`** (paper: "`Gal(k̄/K)` acts on sequences, preserves `𝔥` and fixes the
`u_l`, and its coefficientwise action on `𝒟` is compatible with the action of `𝒟` on `𝓜`"). -/
theorem rel_galois (M : ℕ → ℝ) (K : IntermediateField (RatFunc Fq) Kb) {ι : Type*} [Fintype ι]
    (x : ι → Kst (Kb := Kb) U) (hxK : ∀ l, x l ∈ upowOf U (K : Set Kb)) (σ : Kb ≃ₐ[K] Kb)
    (R : ι → LF p Kb) (hR : Rel Fq p U M x R) : Rel Fq p U M x (fun l => galC p σ (R l)) := by
  let τ : Kb ≃ₐ[RatFunc Fq] Kb := σ.restrictScalars (RatFunc Fq)
  have hτ : ∀ y, τ y = σ y := fun _ => rfl
  have hfixx : ∀ l, galU U τ.toRingEquiv (x l) = x l := by
    intro l
    obtain ⟨a, ha, hae⟩ := hxK l
    rw [ha, galU_mk, WeakZilberPink.Ultraproduct.mk_eq_mk_iff]
    filter_upwards [hae] with n hn
    show σ (a n) = a n
    exact σ.commutes ⟨a n, hn⟩
  have key : ∀ N, ∑ l, truncApply (dgL p U (galC p σ (R l))) N (x l) =
      galU U τ.toRingEquiv (∑ l, truncApply (dgL p U (R l)) N (x l)) := by
    intro N
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold truncApply
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, dgL_coeff, dgL_coeff, galC_coeff, galU_algebraMap,
      SkewLaurent.map_zpow_apply (galU U τ.toRingEquiv) (galU_frob p U τ.toRingEquiv), hfixx]
    rfl
  unfold Rel IsZeroInCompl at *
  simp only [key, frakH_galU]
  exact hR

/-- The fixed field of `Aut(k̄/K)` in `k̄` is `K^perf`. -/
theorem perf_of_fixed (K : IntermediateField (RatFunc Fq) Kb) (c : Kb)
    (hc : ∀ σ : Kb ≃ₐ[K] Kb, σ c = c) : c ∈ perfSet Fq Kb p K := by
  classical
  haveI : Algebra.IsAlgebraic K Kb := Algebra.IsAlgebraic.tower_top (K := RatFunc Fq) K
  haveI : IsAlgClosure K Kb := ⟨inferInstance, inferInstance⟩
  haveI : CharP K p := RingHom.charP (algebraMap K Kb) (algebraMap K Kb).injective p
  haveI : ExpChar K p := ExpChar.prime (Fact.out : p.Prime)
  have hint : IsIntegral K c := (Algebra.IsAlgebraic.isAlgebraic c).isIntegral
  have hroots : ((minpoly K c).aroots Kb).toFinset ⊆ {c} := by
    intro y hy
    rw [Multiset.mem_toFinset, Polynomial.mem_aroots] at hy
    have hmin : minpoly K y = minpoly K c :=
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hy.2
        (minpoly.monic hint)).symm
    obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := K) (E := Kb)).1 hmin
    rw [Finset.mem_singleton, ← hσ]
    exact hc σ
  have hle : (minpoly K c).natSepDegree ≤ 1 := by
    rw [Polynomial.natSepDegree_eq_of_isAlgClosed Kb]
    exact (Finset.card_le_card hroots).trans (Finset.card_singleton c).le
  have hne : (minpoly K c).natSepDegree ≠ 0 :=
    (Polynomial.natSepDegree_ne_zero_iff _).2 (minpoly.natDegree_pos hint).ne'
  have h1 : (minpoly K c).natSepDegree = 1 := by omega
  obtain ⟨n, y, hy⟩ := (minpoly.natSepDegree_eq_one_iff_pow_mem p).1 h1
  refine ⟨n, ?_⟩
  rw [← hy]
  exact y.2

/-- `ψ_λ(Θ x)` read in `𝒟` and then in `𝕃` is `thetaL`. -/
theorem dgL_embedL (w : ℕ) (f : Lk (Kb := Kb) p w) :
    dgL p U (embedL p w Kb f) = embedL p w (Kst (Kb := Kb) U) f := by
  classical
  have hinj : ∀ y : Kb, algebraMap Kb (Kst (Kb := Kb) U) y = 0 ↔ y = 0 := fun y =>
    map_eq_zero_iff _ (algebraMap Kb (Kst (Kb := Kb) U)).injective
  set g : ℤ → Kb := fun n => if (w : ℤ) ∣ n then algebraMap Kb Kb (f.coeff (n / w)) else 0
  have hg : (fun n : ℤ => if (w : ℤ) ∣ n then algebraMap Kb (Kst (Kb := Kb) U) (f.coeff (n / w))
      else 0) = algebraMap Kb (Kst (Kb := Kb) U) ∘ g := by
    funext n
    simp only [g, Function.comp_apply]
    split_ifs <;> simp
  have hsupp : Function.support (algebraMap Kb (Kst (Kb := Kb) U) ∘ g) = Function.support g :=
    Function.support_comp_eq _ (fun {y} => hinj y) g
  unfold embedL
  rw [hg]
  ext k
  rw [dgL_coeff]
  unfold skewOf
  by_cases hb : BddAbove (Function.support g)
  · rw [dif_pos hb, dif_pos (hsupp ▸ hb)]
    rfl
  · rw [dif_neg hb, dif_neg (by rwa [hsupp])]
    exact map_zero _

end Rel

end

end ZilberPinkCurves.Indep
