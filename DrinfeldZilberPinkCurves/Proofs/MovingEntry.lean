module

public import DrinfeldZilberPinkCurves.Infra.MovingDefs
public import DrinfeldZilberPinkCurves.Infra.Stmts
public import DrinfeldZilberPinkLowDim.Proofs.Sec9EntryHeight
public import DrinfeldZilberPinkLowDim.Proofs.Sec9TruncML
public import DrinfeldZilberPinkLowDim.Proofs.Sec5BHPos

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

/-!
# `prop:moving`: the entry bound of [LD, Lemma 9.7] from `lem:hassevar`

Manuscript: release v0.1.0, proof of `prop:moving`, second change: "`𝔥(D^{(ν)} s_{j,N}) ≤
c_{D_0} 𝔥(s_{j,N})` and `𝔥(D^{(ν)} a_α) = 0`, which follow from Lemma `lem:hassevar`. Indeed, after
adjoining to `K` [a finite set] and enlarging `S`, the elements `s_{j,N}`, the monomials in `s_N`
and `a`, and their products with the `β_l` lie in the rings `ℛ_n`. The constant `c_{D_0}` does not
depend on `ν`, and for fixed `N` only finitely many derivative orders occur, so the error term
disappears in the ultralimit."

`entry_height_moving`: `MovingDefs.EntryBound` from `HassevarStmt`. Route: for `β ∈ K^sep` take
`K' = K(β)` with the Hasse structure of `K^sep` (`EntryHeight.exists_ext`) and a finite set `S''` of
places of `K'` containing the poles of `t_0`, of `β` and the places above `S'`
(`EntryHeight.exists_poles_finite`); then `β 𝔪(s_{N,n}, a_n) ∈ O_{K',S''}[w_n]`, `lem:hassevar`
gives `h(D^{(ν)} z) ≤ c h(z) + B(1 + ∑_l h(w_{l,n}))`, `h(z) ≤ h(β) + ∑ m_i h(·)`, and the limit
gives `𝔥 ≤ c (d₀+1) max_j 𝔥(Y_j) q^{-N}/(q-1)` (`h(w) = o(M_n)`, `𝔥(a) = 0`). The constant
`C = c (d₀+1) ∑_j 𝔥(Y_j)/(q-1)` does not depend on `N`, `ν`, `β`.

Author: `arago-opus` (2026-12-30).
-/

universe v w

namespace ZilberPinkCurves.MovingEntry

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec9Draft Filter
open scoped ENNReal Topology

noncomputable section

section Field

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb] [IsAlgClosed Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- `[K'(s) : K'] ≤ [K(s₀) : K]` for `K ≤ K'` and `s ⊆ K(s₀)`, `s₀` finite: `K'(s)` lies in the
`K'`-span of a `K`-basis of `K(s₀)`. -/
theorem finrank_adjoin_le_of_le {K K' : IntermediateField (RatFunc Fq) Kb} (hKK' : K ≤ K')
    (s₀ s : Set Kb) (hs₀ : s₀.Finite) (hs : s ⊆ IntermediateField.adjoin K s₀) :
    Module.finrank K' (IntermediateField.adjoin K' s) ≤
      Module.finrank K (IntermediateField.adjoin K s₀) := by
  classical
  set A := IntermediateField.adjoin K s₀ with hA
  haveI : Finite s₀ := hs₀.to_subtype
  haveI : FiniteDimensional K A := IntermediateField.finiteDimensional_adjoin fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic (R := RatFunc Fq) x).isIntegral.tower_top
  let b := Module.finBasis K A
  let V : Submodule K' Kb := Submodule.span K' (Set.range fun i => ((b i : A) : Kb))
  have hAV : ∀ x ∈ A, x ∈ V := by
    intro x hx
    have hsum := b.sum_repr ⟨x, hx⟩
    have h1 : x = ((∑ i, b.repr ⟨x, hx⟩ i • b i : A) : Kb) := by rw [hsum]
    rw [h1, IntermediateField.coe_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    have h2 : ((b.repr ⟨x, hx⟩ i • b i : A) : Kb) =
        (IntermediateField.inclusion hKK' (b.repr ⟨x, hx⟩ i) : K') • ((b i : A) : Kb) := by
      rw [IntermediateField.coe_smul, Algebra.smul_def, Algebra.smul_def]
      rfl
    rw [h2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have halg : ∀ x ∈ s, IsAlgebraic K' x := fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic (R := RatFunc Fq) x).tower_top K'
  have hle : Subalgebra.toSubmodule (IntermediateField.adjoin K' s).toSubalgebra ≤ V := by
    rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg]
    intro x hx
    have hmono : Algebra.adjoin K' s ≤ Algebra.adjoin K' (A : Set Kb) := Algebra.adjoin_mono hs
    have hx2 := hmono hx
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hx2
    refine (Submodule.span_le.2 ?_) hx2
    intro y hy
    have hyA : y ∈ A := by
      have : Submonoid.closure (A : Set Kb) ≤ A.toSubalgebra.toSubsemiring.toSubmonoid :=
        Submonoid.closure_le.2 fun z hz => hz
      exact this hy
    exact hAV y hyA
  haveI : FiniteDimensional K' V := FiniteDimensional.span_of_finite K' (Set.finite_range _)
  calc Module.finrank K' (IntermediateField.adjoin K' s)
      = Module.finrank K' (Subalgebra.toSubmodule (IntermediateField.adjoin K' s).toSubalgebra) :=
        rfl
    _ ≤ Module.finrank K' V := Submodule.finrank_mono hle
    _ ≤ Fintype.card (Fin (Module.finrank K A)) := finrank_range_le_card _
    _ = _ := Fintype.card_fin _

/-- `EntryHeight.exists_ext` with the Hasse derivatives equal on all of `k̄` (not only on `K'`),
and `K'^sep = K^sep`. -/
theorem exists_ext' (K : IntermediateField (RatFunc Fq) Kb) [FiniteDimensional (RatFunc Fq) K]
    (t₀ : Kb) (ht₀ : IsSeparating Fq K t₀) (D : HasseStr ℤ (Ksep K))
    (hD : D.IsTaylor (algebraMap K (Ksep K) ⟨t₀, ht₀.1⟩)) (β : Kb) (hβ : β ∈ Ksep K) :
    ∃ (K' : IntermediateField (RatFunc Fq) Kb) (_ : FiniteDimensional (RatFunc Fq) K')
      (ht₀' : IsSeparating Fq K' t₀) (D' : HasseStr ℤ (Ksep K'))
      (_ : D'.IsTaylor (algebraMap K' (Ksep K') ⟨t₀, ht₀'.1⟩)),
      K ≤ K' ∧ β ∈ K' ∧ (∀ x : Kb, x ∈ Ksep K' ↔ x ∈ Ksep K) ∧
        ∀ (ν : ℕ) (x : Kb), hasseKb K' D' ν x = hasseKb K D ν x := by
  classical
  letI : Algebra Fq Kb := ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  haveI : IsScalarTower Fq (RatFunc Fq) Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  set K' : IntermediateField (RatFunc Fq) Kb := K ⊔ IntermediateField.adjoin (RatFunc Fq) {β}
    with hK'
  have hβi : IsIntegral (RatFunc Fq) β := (Algebra.IsAlgebraic.isAlgebraic β).isIntegral
  haveI : FiniteDimensional (RatFunc Fq) (IntermediateField.adjoin (RatFunc Fq) {β}) :=
    IntermediateField.adjoin.finiteDimensional hβi
  haveI hK'f : FiniteDimensional (RatFunc Fq) K' := IntermediateField.finiteDimensional_sup _ _
  have hKK' : K ≤ K' := le_sup_left
  have hβK' : β ∈ K' :=
    (le_sup_right : IntermediateField.adjoin (RatFunc Fq) {β} ≤ K')
      (IntermediateField.mem_adjoin_simple_self _ β)
  have hK'sep : ∀ x ∈ K', x ∈ separableClosure K Kb := by
    have : K' ≤ (separableClosure K Kb).restrictScalars (RatFunc Fq) := by
      refine sup_le (fun x hx => ?_) ?_
      · rw [IntermediateField.mem_restrictScalars]
        exact Sec9Proofs.mem_ksep_of_mem K hx
      · rw [IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_restrictScalars]
        exact hβ
    exact fun x hx => (IntermediateField.mem_restrictScalars _).1 (this hx)
  letI : Algebra K K' := (IntermediateField.inclusion hKK').toRingHom.toAlgebra
  haveI : IsScalarTower K K' Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsSeparable K K' := ⟨fun y =>
    IsSeparable.of_algHom _ (IsScalarTower.toAlgHom K K' Kb)
      ((mem_separableClosure_iff).1 (hK'sep y y.2))⟩
  have hsc : ∀ x : Kb, x ∈ separableClosure K' Kb ↔ x ∈ separableClosure K Kb := by
    intro x
    rw [mem_separableClosure_iff, mem_separableClosure_iff]
    exact ⟨fun h => IsSeparable.of_algebra_isSeparable_of_isSeparable K h,
      fun h => IsSeparable.tower_top K' h⟩
  let e : separableClosure K' Kb ≃+* separableClosure K Kb :=
    { toFun := fun x => ⟨x, (hsc x).1 x.2⟩
      invFun := fun y => ⟨y, (hsc y).2 y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  have ht₀' : IsSeparating Fq K' t₀ :=
    ⟨hKK' ht₀.1, ht₀.2.1, fun x hx =>
      Sec9Proofs.EntryHeight.isSeparable_F0_of_mem_ksep K t₀ ht₀ (hK'sep x hx)⟩
  let D' : HasseStr ℤ (separableClosure K' Kb) :=
    { toRingHom := (MvPowerSeries.map e.symm.toRingHom).comp (D.toRingHom.comp e.toRingHom)
      constantCoeff_apply' := fun f => by
        simp only [RingHom.comp_apply, MvPowerSeries.constantCoeff_map]
        rw [D.constantCoeff_apply']
        exact e.symm_apply_apply f
      map_algebraMap' := fun c => by
        simp only [algebraMap_int_eq, eq_intCast, map_intCast] }
  have hD' : D'.IsTaylor (algebraMap K' (separableClosure K' Kb) ⟨t₀, ht₀'.1⟩) := by
    show (MvPowerSeries.map e.symm.toRingHom) (D (e _)) = _
    have he : e (algebraMap K' (separableClosure K' Kb) ⟨t₀, ht₀'.1⟩) =
        algebraMap K (separableClosure K Kb) ⟨t₀, ht₀.1⟩ := rfl
    rw [he, hD, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X]
    rfl
  refine ⟨K', hK'f, ht₀', D', hD', hKK', hβK', hsc, fun ν x => ?_⟩
  by_cases hx : x ∈ separableClosure K Kb
  · simp only [Sec9Draft.hasseKb, dif_pos hx, dif_pos ((hsc x).2 hx), HasseStr.hasse]
    rfl
  · simp only [Sec9Draft.hasseKb, dif_neg hx, dif_neg (fun h => hx ((hsc x).1 h))]

/-- Finitely many places of `K'` carry the poles of a finite set of elements. -/
theorem exists_poles (K' : IntermediateField (RatFunc Fq) Kb) [FiniteDimensional (RatFunc Fq) K']
    (E : Finset K') :
    ∃ T : Finset (ValuationSubring K'), ∀ e ∈ E, ∀ O : ValuationSubring K', O ≠ ⊤ → O ∉ T →
      e ∈ O := by
  classical
  letI : Algebra Fq Kb := ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  haveI : IsScalarTower Fq (RatFunc Fq) Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let poleSet : K' → Finset (TauCeti.Place Fq K') := fun a =>
    if h : a = 0 then ∅ else
      (TauCeti.Divisor.poles (ZilberPinkLowDim.Sec9Proofs.hFK K') (Units.mk0 a h)).support
  have hpole : ∀ (a : K') (P : TauCeti.Place Fq K'), a ∉ P.integers → P ∈ poleSet a := by
    intro a P ha
    have h0 : a ≠ 0 := by rintro rfl; exact ha P.integers.zero_mem
    simp only [poleSet, dif_neg h0]
    rw [TauCeti.Divisor.mem_support_poles_iff]
    have := mt P.mem_integers_iff_ord_nonneg.2 ha
    simp only [Units.val_mk0]
    omega
  have hq2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  have hplace : ∀ O : ValuationSubring K', O ≠ ⊤ → ∃ P : TauCeti.Place Fq K', P.integers = O :=
    fun O hO => (TauCeti.Place.existsUnique_integers_eq (ZilberPinkLowDim.Sec9Proofs.hFK K')
      (fun c => ZilberPinkLowDim.Sec9Proofs.TruncMLParts.mem_valSubring_of_pow_eq O _ _ hq2
        (by rw [← map_pow, FiniteField.pow_card]))
      hO).exists
  refine ⟨E.biUnion fun e => (poleSet e).image TauCeti.Place.integers, fun e he O hO hOT => ?_⟩
  obtain ⟨P, rfl⟩ := hplace O hO
  by_contra hn
  exact hOT (Finset.mem_biUnion.2 ⟨e, he, Finset.mem_image.2 ⟨P, hpole _ P hn, rfl⟩⟩)

/-- **Enlarging `S` to `K' ⊇ K`**: a finite set `S''` of places of `K'` containing the poles of
`t_0` and of `β ∈ K'`, such that `O_{K,S'} ⊆ O_{K',S''}`. -/
theorem exists_S'' {K K' : IntermediateField (RatFunc Fq) Kb} (hKK' : K ≤ K')
    [FiniteDimensional (RatFunc Fq) K'] (S' : Finset (ValuationSubring K)) (t₀ β : Kb)
    (ht₀ : t₀ ∈ K') (hβ : β ∈ K') :
    ∃ S'' : Finset (ValuationSubring K'),
      (∀ O : ValuationSubring K', O ≠ ⊤ → O ∉ S'' → (⟨t₀, ht₀⟩ : K') ∈ O) ∧
      β ∈ okS K' S'' ∧ okS K S' ⊆ okS K' S'' := by
  classical
  have hz : ∀ O : ValuationSubring K, ∃ z : K, O ≠ ⊤ → z ∉ O := by
    intro O
    by_cases hO : O = ⊤
    · exact ⟨0, fun h => absurd hO h⟩
    · by_contra h
      push_neg at h
      exact hO (eq_top_iff.2 fun z _ => (h z).2)
  choose z hz using hz
  let E : Finset K' := insert ⟨t₀, ht₀⟩ (insert ⟨β, hβ⟩
    (S'.image fun O => IntermediateField.inclusion hKK' (z O)))
  obtain ⟨T, hT⟩ := exists_poles K' E
  refine ⟨T, fun O hO hOT => hT _ (Finset.mem_insert_self _ _) O hO hOT,
    ⟨hβ, fun O hO hOT => hT _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) O hO hOT⟩,
    ?_⟩
  rintro y ⟨hy, hP⟩
  refine ⟨hKK' hy, fun O' hO' hO'T => ?_⟩
  by_contra hyO
  set O : ValuationSubring K := O'.comap (IntermediateField.inclusion hKK').toRingHom with hOdef
  have hyO' : (⟨y, hy⟩ : K) ∉ O := hyO
  have hOt : O ≠ ⊤ := fun h => hyO' (h ▸ trivial)
  have hOS : O ∈ S' := by
    by_contra h
    exact hyO' (hP O hOt h)
  have hzO := hz O hOt
  have hzE : IntermediateField.inclusion hKK' (z O) ∈ E :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hOS))
  exact hzO (hT _ hzE O' hO' hO'T)

end Field


variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb] [IsAlgClosed Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (p : ℕ) [Fact p.Prime] [CharP Kb p] (w : ℕ) (U : Ultrafilter ℕ) (M : ℕ → ℝ)

/-- **The entry bound in the moving setting** (from `lem:hassevar`). -/
theorem entry_height_moving (hh : ZilberPinkCurves.HassevarStmt Fq Kb)
    (hq : Fintype.card Fq = p ^ w) (hU : UltraSetting U M)
    (G : ProdModule Fq Kb) (K : IntermediateField (RatFunc Fq) Kb)
    (hKf : FiniteDimensional (RatFunc Fq) K)
    (t₀ : Kb) (ht₀ : IsSeparating Fq K t₀) (D : HasseStr ℤ (Ksep K))
    (hD : D.IsTaylor (algebraMap K (Ksep K) ⟨t₀, ht₀.1⟩)) (S : Finset (ValuationSubring K))
    (hS : ∀ O : ValuationSubring K, O ≠ ⊤ → O ∉ S → (⟨t₀, ht₀.1⟩ : K) ∈ O)
    (D₀ t : ℕ) (wv : Fin t → ℕ → Kb) (hw : ∀ l n, wv l n ∈ Ksep K)
    (hdeg : ∀ n, fullDeg K (fun l => wv l n) ≤ D₀)
    (hwh : ∀ l, Tendsto (fun n => ZilberPink.Infra.FFHeight.stdHeight Fq Kb (wv l n) / M n) atTop
      (𝓝 0))
    (Zc : Fin G.cd.ℓ → ℤ → Kb) (x Y : Fin G.n → Kst (Kb := Kb) U)
    (c : Fin G.n → ℕ → Kst (Kb := Kb) U) (hTr : MovingDefs.TruncMLCore p w U M G K D Zc x Y c)
    (S' : Finset (ValuationSubring K)) (hSS : S ⊆ S')
    (hmov : ∀ j N, x j - uTrunc p w U G (AlgEquiv.refl : Kb ≃ₐ[K] Kb)
        (fun j => Zc (G.cd.cls j)) c Y j N ∈
      MovingDefs.seqIn U (fun n => okSAdj K S' (fun l => wv l n)))
    {ta : ℕ} (d₀ : ℕ) (a : Fin ta → Kst (Kb := Kb) U)
    (ha : ∀ k, a k ∈ MovingDefs.seqIn U (fun n => okSAdj K S (fun l => wv l n)) ∧
      hgt (Fq := Fq) U M (a k) = 0) :
    MovingDefs.EntryBound p w U M G K D Zc x Y c d₀ a := by
  classical
  letI : Algebra Fq Kb := ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  haveI : IsScalarTower Fq (RatFunc Fq) Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hUa : (U : Filter ℕ) ≤ atTop := hU.1.trans Nat.cofinite_eq_atTop.le
  obtain ⟨cD, hcD⟩ := hh (max D₀ 1) (le_max_right _ _)
  set cD' : ℝ := max cD 0 with hcD'
  have hcD'0 : 0 ≤ cD' := le_max_right _ _
  set q : ℝ := (Fintype.card Fq : ℝ) with hqdef
  have hq1 : 1 < q := by rw [hqdef]; exact_mod_cast Fintype.one_lt_card
  set yt : ℝ := ∑ j, (hgt (Fq := Fq) U M (Y j)).toReal with hyt
  have hyt0 : 0 ≤ yt := Finset.sum_nonneg fun j _ => ENNReal.toReal_nonneg
  have hYh : ∀ j, hgt (Fq := Fq) U M (Y j) < ⊤ := fun j => (hTr.1 j).2
  have hsh := hTr.2.2.2.1
  have hq0 : (0 : ℝ) < q - 1 := by linarith
  refine ⟨cD' * ((d₀ + 1) * yt / (q - 1)), mul_nonneg hcD'0 (by positivity),
    fun N ν β hβ m hm => ?_⟩
  -- representatives
  choose sq hsq hsqS using fun j => hmov j N
  choose aq haq haqS using fun k => (ha k).1
  let r : ℕ → Fin G.n ⊕ Fin ta → Kb := fun n => Sum.elim (fun j => sq j n) (fun k => aq k n)
  have hrep : ∀ i, Sum.elim (fun j => x j - uTrunc p w U G (AlgEquiv.refl : Kb ≃ₐ[K] Kb)
      (fun j => Zc (G.cd.cls j)) c Y j N) a i = Ultraproduct.mk U _ (fun n => r n i) := by
    rintro (j | k)
    · exact hsq j
    · exact haq k
  have helt : dg U β * (m.prod fun i e => (Sum.elim (fun j => x j - uTrunc p w U G
      (AlgEquiv.refl : Kb ≃ₐ[K] Kb) (fun j => Zc (G.cd.cls j)) c Y j N) a i) ^ e) =
      Ultraproduct.mk U _ (fun n => β * m.prod fun i e => r n i ^ e) := by
    simp only [hrep]
    have hpi : (fun n => m.prod fun i e => r n i ^ e) = m.prod fun i e => (fun n => r n i) ^ e := by
      funext n; simp [Finsupp.prod, Finset.prod_apply, Pi.pow_apply]
    rw [show (fun n => β * m.prod fun i e => r n i ^ e) =
      (fun _ => β) * (fun n => m.prod fun i e => r n i ^ e) from rfl, map_mul, hpi,
      map_finsuppProd]
    simp only [map_pow]
    rfl
  rw [helt, Sec9Proofs.DetKernel.Dst_mk, hgt, frakH_mk]
  -- the field `K' = K(β)` and the pole set `S''`
  obtain ⟨K', hK'f, ht₀', D', hD', hKK', hβK', hsc, hDD⟩ := exists_ext' K t₀ ht₀ D hD β hβ
  obtain ⟨S'', hS'', hβS, hSS''⟩ := exists_S'' hKK' S' t₀ β ht₀'.1 hβK'
  obtain ⟨B, hB⟩ := hcD K' hK'f t₀ ht₀' D' hD' S'' hS'' (t + 1) ν (Nat.succ_pos _)
  set B' : ℝ := max B 0 with hB'
  have hB'0 : 0 ≤ B' := le_max_right _ _
  -- the padded list `w'_n = (w_n, 0)`
  let wv' : ℕ → Fin (t + 1) → Kb := fun n => Fin.snoc (fun l => wv l n) 0
  have hadj : ∀ n, okSAdj K' S'' (fun l => wv l n) ⊆ okSAdj K' S'' (wv' n) := fun n => by
    unfold okSAdj
    refine Subring.closure_mono (Set.union_subset_union_right _ ?_)
    rintro _ ⟨l, rfl⟩
    exact ⟨Fin.castSucc l, by simp [wv']⟩
  have hw' : ∀ n l, wv' n l ∈ Ksep K' := fun n l => by
    refine Fin.lastCases ?_ (fun i => ?_) l
    · simp only [wv', Fin.snoc_last]; exact (Ksep K').zero_mem
    · simp only [wv', Fin.snoc_castSucc]; exact (hsc _).2 (hw i n)
  have hdeg' : ∀ n, fullDeg K' (wv' n) ≤ max D₀ 1 := fun n => by
    refine le_trans ?_ ((hdeg n).trans (le_max_left _ _))
    refine finrank_adjoin_le_of_le hKK' _ _ (Set.finite_range _) ?_
    rintro _ ⟨l, rfl⟩
    refine Fin.lastCases ?_ (fun i => ?_) l
    · simp only [wv', Fin.snoc_last]; exact IntermediateField.zero_mem _
    · simp only [wv', Fin.snoc_castSucc]
      exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  have hsum' : ∀ n, ∑ l, ZilberPink.Infra.FFHeight.stdHeight Fq Kb (wv' n l) =
      ∑ l, ZilberPink.Infra.FFHeight.stdHeight Fq Kb (wv l n) := fun n => by
    rw [Fin.sum_univ_castSucc]
    simp only [wv', Fin.snoc_castSucc, Fin.snoc_last, Sec9Proofs.stdH_zero, add_zero]
  have hokS : okS K S ⊆ okS K' S'' := fun y hy =>
    hSS'' (by obtain ⟨hy1, hy2⟩ := hy
              exact ⟨hy1, fun O h1 h2 => hy2 O h1 fun h => h2 (hSS h)⟩)
  have hR1 : ∀ n, okSAdj K S (fun l => wv l n) ⊆ okSAdj K' S'' (fun l => wv l n) := fun n => by
    unfold okSAdj
    exact Subring.closure_mono (Set.union_subset_union_left _ hokS)
  have hR2 : ∀ n, okSAdj K S' (fun l => wv l n) ⊆ okSAdj K' S'' (fun l => wv l n) := fun n => by
    unfold okSAdj
    exact Subring.closure_mono (Set.union_subset_union_left _ hSS'')
  have hev : ∀ᶠ n in (U : Filter ℕ), ∀ i, r n i ∈ okSAdj K' S'' (fun l => wv l n) := by
    filter_upwards [Filter.eventually_all.2 hsqS, Filter.eventually_all.2 haqS] with n h1 h2
    rintro (j | k)
    · exact hR2 n (h1 j)
    · exact hR1 n (h2 k)
  -- the pointwise bound
  have hpt : ∀ᶠ n in (U : Filter ℕ), ZilberPink.Infra.FFHeight.stdHeight Fq Kb
      (hasseKb K D ν (β * m.prod fun i e => r n i ^ e)) ≤
      ∑ i ∈ (Finset.univ : Finset ((Fin G.n ⊕ Fin ta) ⊕ Fin t)),
        Sum.elim (fun i => cD' * (m i : ℝ)) (fun _ => B') i *
          ZilberPink.Infra.FFHeight.stdHeight Fq Kb
            (Sum.elim (fun i => r n i) (fun l => wv l n) i) +
        (cD' * ZilberPink.Infra.FFHeight.stdHeight Fq Kb β + B') := by
    filter_upwards [hev] with n hn
    set z := β * m.prod fun i e => r n i ^ e with hz
    have hzR : z ∈ okSAdj K' S'' (wv' n) := by
      refine hadj n (Subring.mul_mem _ (Subring.subset_closure (Or.inl hβS)) ?_)
      exact Subring.prod_mem _ fun i _ => Subring.pow_mem _ (hn i) _
    have h1 := hB (wv' n) (hw' n) (hdeg' n) z hzR
    have h2 := Sec5BHPos.stdHeight_le_projHeight (Fq := Fq)
      (fun k : Fin (ν + 1) => hasseKb K' D' k z) (Fin.last ν)
    simp only [Fin.val_last] at h2
    rw [hDD] at h2
    have hz0 := Sec9Proofs.stdH_nonneg (Fq := Fq) (Kb := Kb) z
    have hzle : ZilberPink.Infra.FFHeight.stdHeight Fq Kb z ≤
        ZilberPink.Infra.FFHeight.stdHeight Fq Kb β +
          ∑ i, (m i : ℝ) * ZilberPink.Infra.FFHeight.stdHeight Fq Kb (r n i) := by
      refine (Sec9Proofs.stdH_mul_le _ _).trans (add_le_add_right ?_ _)
      unfold Finsupp.prod
      refine (Sec9Proofs.EntryHeight.stdH_prod_le _ _).trans ?_
      calc ∑ i ∈ m.support, ZilberPink.Infra.FFHeight.stdHeight Fq Kb (r n i ^ m i)
          = ∑ i ∈ m.support, (m i : ℝ) * ZilberPink.Infra.FFHeight.stdHeight Fq Kb (r n i) :=
            Finset.sum_congr rfl fun i _ => Sec9Proofs.stdH_pow _ _
        _ ≤ ∑ i, (m i : ℝ) * ZilberPink.Infra.FFHeight.stdHeight Fq Kb (r n i) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
              mul_nonneg (Nat.cast_nonneg _) (Sec9Proofs.stdH_nonneg _)
    have hws0 : 0 ≤ ∑ l, ZilberPink.Infra.FFHeight.stdHeight Fq Kb (wv l n) :=
      Finset.sum_nonneg fun l _ => Sec9Proofs.stdH_nonneg _
    rw [hsum' n] at h1
    have h3 : cD * ZilberPink.Infra.FFHeight.stdHeight Fq Kb z ≤
        cD' * ZilberPink.Infra.FFHeight.stdHeight Fq Kb z :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hz0
    have h4 : B * (1 + ∑ l, ZilberPink.Infra.FFHeight.stdHeight Fq Kb (wv l n)) ≤
        B' * (1 + ∑ l, ZilberPink.Infra.FFHeight.stdHeight Fq Kb (wv l n)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    have h5 := mul_le_mul_of_nonneg_left hzle hcD'0
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have e1 : ∑ i, cD' * (m i : ℝ) * ZilberPink.Infra.FFHeight.stdHeight Fq Kb (r n i) =
        cD' * ∑ i, (m i : ℝ) * ZilberPink.Infra.FFHeight.stdHeight Fq Kb (r n i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ l : Fin t, B' * ZilberPink.Infra.FFHeight.stdHeight Fq Kb (wv l n) =
        B' * ∑ l, ZilberPink.Infra.FFHeight.stdHeight Fq Kb (wv l n) := by
      rw [Finset.mul_sum]
    rw [e1, e2]
    nlinarith
  have hbd := Sec9Proofs.EntryHeight.seqHt_le_lin U M hU _ Finset.univ _
    (fun i => by rcases i with i | l
                 · exact mul_nonneg hcD'0 (Nat.cast_nonneg _)
                 · exact hB'0) _ _ hpt
  refine hbd.trans ?_
  set ε : ℝ := q ^ (-(N : ℤ)) / (q - 1) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hεE : ((Fintype.card Fq : ℝ≥0∞) ^ N)⁻¹ / ((Fintype.card Fq : ℝ≥0∞) - 1) =
      ENNReal.ofReal ε := by
    rw [hε, ENNReal.ofReal_div_of_pos hq0, zpow_neg, zpow_natCast,
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by linarith),
      ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one, hqdef, ENNReal.ofReal_natCast]
  have ha0 : ∀ k, seqHt (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U
      (fun n => r n (Sum.inr k)) = 0 := by
    intro k
    have := (ha k).2
    rw [hgt, haq k, frakH_mk] at this
    exact this
  have hw0 : ∀ l, seqHt (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U (fun n => wv l n) = 0 := by
    intro l
    unfold seqHt
    have := ENNReal.tendsto_ofReal ((hwh l).mono_left hUa)
    rw [ENNReal.ofReal_zero] at this
    exact this.limsup_eq
  have hs0 : ∀ j, seqHt (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U (fun n => r n (Sum.inl j)) ≤
      ENNReal.ofReal ((hgt (Fq := Fq) U M (Y j)).toReal * ε) := by
    intro j
    have h1 := hsh j N
    rw [show (fun n => r n (Sum.inl j)) = sq j from rfl, ← frakH_mk, ← hsq j]
    refine h1.trans (le_of_eq ?_)
    rw [mul_div_assoc, hεE, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ne_of_lt (hYh j))]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, ha0, hw0, mul_zero, Finset.sum_const_zero, add_zero]
  calc ∑ j, ENNReal.ofReal (cD' * (m (Sum.inl j) : ℝ)) *
        seqHt (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U (fun n => r n (Sum.inl j))
      ≤ ∑ j, ENNReal.ofReal (cD' * (m (Sum.inl j) : ℝ) *
          ((hgt (Fq := Fq) U M (Y j)).toReal * ε)) :=
        Finset.sum_le_sum fun j _ => by
          rw [ENNReal.ofReal_mul (mul_nonneg hcD'0 (Nat.cast_nonneg _))]
          exact mul_le_mul_right (hs0 j) _
    _ = ENNReal.ofReal (∑ j, cD' * (m (Sum.inl j) : ℝ) *
          ((hgt (Fq := Fq) U M (Y j)).toReal * ε)) :=
        (ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hmj : ∀ j, (m (Sum.inl j) : ℝ) ≤ d₀ + 1 := fun j => by
          exact_mod_cast (Finsupp.le_degree (Sum.inl j) m).trans hm
        calc ∑ j, cD' * (m (Sum.inl j) : ℝ) * ((hgt (Fq := Fq) U M (Y j)).toReal * ε)
            ≤ ∑ j, cD' * ((d₀ : ℝ) + 1) * ((hgt (Fq := Fq) U M (Y j)).toReal * ε) :=
              Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hmj j) hcD'0)
                  (by positivity)
          _ = cD' * ((d₀ + 1) * yt / (q - 1)) * q ^ (-(N : ℤ)) := by
              rw [← Finset.mul_sum, ← Finset.sum_mul, hε, hyt]
              ring

end

end ZilberPinkCurves.MovingEntry
