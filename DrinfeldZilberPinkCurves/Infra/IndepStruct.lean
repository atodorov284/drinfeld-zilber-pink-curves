module

public import DrinfeldZilberPinkCurves.Infra.IndepRel
public import DrinfeldZilberPinkLowDim.Proofs.Sec9Algind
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
# Truncation data and the representation of `e_N` (`trunc_struct`, leaf I-INDEP)

Manuscript: release v0.1.0, proof of Proposition 6.5 (`main.tex` l. 352-357), with [LD, Lemma 9.6]
(`truncML_proof`).

* `exists_intOut_finset`: finitely many elements of `K` have poles in a common finite set
  (adapted from the proof of `ZilberPinkLowDim.Sec9Proofs.TruncMLParts.exists_poleSet`,
  `Proofs/Sec9TruncML.lean`).
* `eN_struct`: if `u_{l,N} = ∑_i z_{l,-i} Γ_{l,N,i}` and `σu_{l,N} = ∑_i σ(z_{l,-i}) Γ_{l,N,i}` with
  `Γ ∈ C^*`, then `e_N^{p^e} = ∑_ν c_ν β_ν`, `(σe_N)^{p^e} = ∑_ν c_ν σ(β_ν)` with `O((N+1)^2)` terms.
* `trunc_struct`: the data from `truncML_proof`.

Author: `kummer-opus` (2026-12-30).
-/

universe v w

namespace ZilberPinkCurves.Indep

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5 ZilberPinkLowDim.Sec9Draft Filter
open ZilberPinkLowDim.Sec9Proofs.TruncMLParts (IntOut intRing mem_valSubring_of_pow_eq)
open scoped ENNReal Topology

noncomputable section

section Struct

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

theorem intOut_mono {K : IntermediateField (RatFunc Fq) Kb} {S S' : Finset (ValuationSubring K)}
    (h : S ⊆ S') {y : Kb} (hy : IntOut K S y) : IntOut K S' y := by
  obtain ⟨hyK, hP⟩ := hy
  exact ⟨hyK, fun O hO hOS => hP O hO fun h' => hOS (h h')⟩

/-- Finitely many elements of `K` have poles in a common finite set of places (adapted from the
proof of `Sec9Proofs.TruncMLParts.exists_poleSet`, `Proofs/Sec9TruncML.lean`). -/
theorem exists_intOut_finset (K : IntermediateField (RatFunc Fq) Kb)
    (hKf : FiniteDimensional (RatFunc Fq) K) (E : Finset Kb) :
    ∃ S : Finset (ValuationSubring K), ∀ e ∈ E, e ∈ K → IntOut K S e := by
  classical
  letI : Algebra Fq Kb := ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  haveI : IsScalarTower Fq (RatFunc Fq) Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FiniteDimensional (RatFunc Fq) K := hKf
  let poleSet : K → Finset (TauCeti.Place Fq K) := fun a =>
    if h : a = 0 then ∅ else (TauCeti.Divisor.poles (Sec9Proofs.hFK K) (Units.mk0 a h)).support
  have hpole : ∀ (a : K) (P : TauCeti.Place Fq K), a ∉ P.integers → P ∈ poleSet a := by
    intro a P ha
    have h0 : a ≠ 0 := by rintro rfl; exact ha P.integers.zero_mem
    simp only [poleSet, dif_neg h0]
    rw [TauCeti.Divisor.mem_support_poles_iff]
    have := mt P.mem_integers_iff_ord_nonneg.2 ha
    simp only [Units.val_mk0]
    omega
  let S : Finset (ValuationSubring K) := E.biUnion fun e =>
    if h : e ∈ K then (poleSet ⟨e, h⟩).image TauCeti.Place.integers else ∅
  have hq2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  have hplace : ∀ O : ValuationSubring K, O ≠ ⊤ → ∃ P : TauCeti.Place Fq K, P.integers = O :=
    fun O hO => (TauCeti.Place.existsUnique_integers_eq (Sec9Proofs.hFK K)
      (fun c => mem_valSubring_of_pow_eq O _ _ hq2 (by rw [← map_pow, FiniteField.pow_card]))
      hO).exists
  refine ⟨S, fun e heE he => ⟨he, fun O hO hOS => ?_⟩⟩
  obtain ⟨P, rfl⟩ := hplace O hO
  by_contra hn
  exact hOS (Finset.mem_biUnion.2 ⟨e, heE, by
    rw [dif_pos he]; exact Finset.mem_image.2 ⟨P, hpole _ P hn, rfl⟩⟩)

end Struct

section EN

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (p : ℕ) [Fact p.Prime] [CharP Kb p] [PerfectRing Kb p] (U : Ultrafilter ℕ)

local notation "s₀" => (frobeniusEquiv (Kst (Kb := Kb) U) p : RingAut (Kst (Kb := Kb) U))

/-- `e_N = ∑_l R_{l,N}(u_{l,N})`. -/
def eN {ι : Type*} [Fintype ι] (R : ι → LF p Kb) (u : ι → ℕ → Kst (Kb := Kb) U) (N : ℕ) :
    Kst (Kb := Kb) U :=
  ∑ l, truncApply (dgL p U (R l)) N (u l N)

theorem frob_pow_apply (e : ℕ) (y : Kst (Kb := Kb) U) : (s₀ ^ e) y = y ^ (p ^ e) := by
  induction e with
  | zero => simp
  | succ n ih =>
    have hs : (s₀ ^ (n + 1)) y = frobeniusEquiv (Kst (Kb := Kb) U) p ((s₀ ^ n) y) := by
      rw [pow_succ']; rfl
    rw [hs, ih, frobeniusEquiv_apply, frobenius_def, ← pow_mul, ← pow_succ]

/-- `(τ_0^k v)^{p^e} = v^{p^{k+e}}` for `k + e ≥ 0`. -/
theorem frob_zpow_pow (k : ℤ) (e : ℕ) (hke : 0 ≤ k + e) (v : Kst (Kb := Kb) U) :
    ((s₀ ^ k) v) ^ (p ^ e) = v ^ (p ^ (k + e).toNat) := by
  rw [← frob_pow_apply, ← RingAut.mul_apply, ← zpow_natCast, ← zpow_add,
    show (e : ℤ) + k = ((k + e).toNat : ℕ) by omega, zpow_natCast, frob_pow_apply]

theorem dg_eq_alg' (c : Kb) : dg U c = algebraMap Kb (Kst (Kb := Kb) U) c := rfl

/-- **The representation of `e_N`** (paper l. 354). -/
theorem eN_struct (K : IntermediateField (RatFunc Fq) Kb) (hKf : FiniteDimensional (RatFunc Fq) K)
    (D : HasseStr ℤ (Ksep K)) (σ : Kb ≃ₐ[K] Kb) {ι : Type*} [Fintype ι]
    (R : ι → LF p Kb) (hRK : ∀ l k, (R l).coeff k ∈ perfSet Fq Kb p K)
    (zl : ι → ℤ → Kb) (hz : ∀ l m, zl l m ∈ Ksep K) (u uσ : ι → ℕ → Kst (Kb := Kb) U)
    (Γ : ι → ℕ → ℕ → Kst (Kb := Kb) U) (hΓ : ∀ l N i, Γ l N i ∈ Cstar U K D)
    (hu : ∀ l N, u l N = ∑ i ∈ Finset.range (N + 1), dg U (zl l (-(i : ℤ))) * Γ l N i)
    (huσ : ∀ l N, uσ l N = ∑ i ∈ Finset.range (N + 1), dg U (σ (zl l (-(i : ℤ)))) * Γ l N i)
    (S' : Finset (ValuationSubring K)) (huS : ∀ l N, u l N ∈ upowOf U {y | IntOut K S' y})
    (N : ℕ) :
    ∃ (e b : ℕ) (β : Fin b → Kb) (c : Fin b → Kst (Kb := Kb) U)
      (S : Finset (ValuationSubring K)),
      (b : ℝ≥0∞) ≤ (2 * Fintype.card ι : ℝ≥0∞) * ((N : ℝ≥0∞) + 1) ^ 2 ∧ (∀ ν, β ν ∈ Ksep K) ∧
      (∀ ν, c ν ∈ Cstar U K D) ∧
      eN p U R u N ^ (p ^ e) = ∑ ν, c ν * dg U (β ν) ∧
      ∑ ν, c ν * dg U (β ν) ∈ upowOf U {y : Kb | ∃ hy : y ∈ K, PolesIn K S ⟨y, hy⟩} ∧
      eN p U R uσ N ^ (p ^ e) = ∑ ν, c ν * dg U (σ (β ν)) := by
  classical
  choose mf hmf using hRK
  set I : Finset ℤ := Finset.Icc (-(N : ℤ)) N with hI
  set e : ℕ := N + ∑ l, ∑ k ∈ I, mf l k with he
  have hmfe : ∀ l, ∀ k ∈ I, mf l k ≤ e := by
    intro l k hk
    have h1 : mf l k ≤ ∑ k ∈ I, mf l k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk
    have h2 : ∑ k ∈ I, mf l k ≤ ∑ l, ∑ k ∈ I, mf l k :=
      Finset.single_le_sum (f := fun l => ∑ k ∈ I, mf l k) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l)
    omega
  have hNe : N ≤ e := by omega
  have hrK : ∀ l, ∀ k ∈ I, (R l).coeff k ^ (p ^ e) ∈ K := by
    intro l k hk
    have : (R l).coeff k ^ (p ^ e) = ((R l).coeff k ^ (p ^ mf l k)) ^ (p ^ (e - mf l k)) := by
      rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' (hmfe l k hk)]
    rw [this]
    exact pow_mem (hmf l k) _
  set m : ℤ → ℕ := fun k => (k + e).toNat with hm
  -- `e_N^{p^e}` through the `u_{l,N}`
  have hE1 : ∀ v : ι → ℕ → Kst (Kb := Kb) U, eN p U R v N ^ (p ^ e) =
      ∑ l, ∑ k ∈ I, algebraMap Kb (Kst (Kb := Kb) U) ((R l).coeff k ^ (p ^ e)) *
        v l N ^ (p ^ m k) := by
    intro v
    have hF : ∀ y : Kst (Kb := Kb) U, y ^ (p ^ e) = iterateFrobenius (Kst (Kb := Kb) U) p e y :=
      fun y => (iterateFrobenius_def p e y).symm
    rw [hF]
    unfold eN truncApply
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [map_mul, ← hF, ← hF, dgL_coeff, ← map_pow]
    congr 1
    refine frob_zpow_pow p U k e ?_ _
    simp only [hI, Finset.mem_Icc] at hk
    omega
  -- the index set `T = ι × [-N, N] × [0, N]`
  let kOf : Fin (2 * N + 1) → ℤ := fun t => ((t : ℕ) : ℤ) - N
  have hkI : ∀ t, kOf t ∈ I := by
    intro t
    simp only [hI, Finset.mem_Icc, kOf]
    have := t.2
    omega
  let T := ι × Fin (2 * N + 1) × Fin (N + 1)
  let βof : (ι → ℤ → Kb) → T → Kb := fun z' t =>
    (R t.1).coeff (kOf t.2.1) ^ (p ^ e) * z' t.1 (-((t.2.2 : ℕ) : ℤ)) ^ (p ^ m (kOf t.2.1))
  let cT : T → Kst (Kb := Kb) U := fun t => Γ t.1 N t.2.2 ^ (p ^ m (kOf t.2.1))
  have hreidx : ∀ g : ℤ → Kst (Kb := Kb) U, ∑ k ∈ I, g k = ∑ t : Fin (2 * N + 1), g (kOf t) := by
    intro g
    rw [Fin.sum_univ_eq_sum_range (fun t => g ((t : ℤ) - N))]
    refine Finset.sum_nbij' (fun k => (k + N).toNat) (fun t => (t : ℤ) - N) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_coe, hI, Finset.mem_Icc, Finset.mem_range] at hk ⊢
      omega
    · intro t ht
      simp only [Finset.mem_coe, hI, Finset.mem_Icc, Finset.mem_range] at ht ⊢
      omega
    · intro k hk
      simp only [Finset.mem_coe, hI, Finset.mem_Icc] at hk
      omega
    · intro t _
      simp
    · intro k hk
      simp only [Finset.mem_coe, hI, Finset.mem_Icc] at hk
      congr 1
      omega
  have hrep : ∀ (v : ι → ℕ → Kst (Kb := Kb) U) (z' : ι → ℤ → Kb),
      (∀ l, v l N = ∑ i ∈ Finset.range (N + 1), dg U (z' l (-(i : ℤ))) * Γ l N i) →
      eN p U R v N ^ (p ^ e) = ∑ t : T, cT t * dg U (βof z' t) := by
    intro v z' hv
    rw [hE1 v, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Fintype.sum_prod_type, hreidx]
    refine Finset.sum_congr rfl fun t1 _ => ?_
    rw [hv l, ← iterateFrobenius_def p (m (kOf t1)), map_sum, Finset.mul_sum, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [cT, βof, map_mul, iterateFrobenius_def, dg_eq_alg', map_pow]
    ring
  -- σ on the `β`
  have hσβ : ∀ t, σ (βof zl t) = βof (fun l k => σ (zl l k)) t := by
    intro t
    simp only [βof, map_mul, map_pow]
    congr 1
    rw [← map_pow]
    exact σ.commutes ⟨_, hrK t.1 _ (hkI t.2.1)⟩
  -- poles
  obtain ⟨Sr, hSr⟩ := exists_intOut_finset K hKf
    ((Finset.univ ×ˢ I).image fun q : ι × ℤ => (R q.1).coeff q.2 ^ (p ^ e))
  have hmemE : eN p U R u N ^ (p ^ e) ∈
      upowOf U {y : Kb | ∃ hy : y ∈ K, PolesIn K (S' ∪ Sr) ⟨y, hy⟩} := by
    choose a ha hae using huS
    refine ⟨fun n => ∑ l, ∑ k ∈ I, (R l).coeff k ^ (p ^ e) * a l N n ^ (p ^ m k), ?_, ?_⟩
    · rw [hE1 u]
      have : (fun n => ∑ l, ∑ k ∈ I, (R l).coeff k ^ (p ^ e) * a l N n ^ (p ^ m k)) =
          ∑ l, ∑ k ∈ I, (fun _ : ℕ => (R l).coeff k ^ (p ^ e)) * (a l N) ^ (p ^ m k) := by
        funext n
        simp [Finset.sum_apply]
      rw [this, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_pow (WeakZilberPink.Ultraproduct.mk U (fun _ : ℕ => Kb)) (a l N), ← ha l N]
      rfl
    · have hall : ∀ᶠ n in (U : Filter ℕ), ∀ l, IntOut K S' (a l N n) :=
        Filter.eventually_all.2 fun l => hae l N
      filter_upwards [hall] with n hn
      show IntOut K (S' ∪ Sr) _
      refine (intRing K (S' ∪ Sr)).sum_mem fun l _ => (intRing K (S' ∪ Sr)).sum_mem fun k hk =>
        (intRing K (S' ∪ Sr)).mul_mem ?_ ((intRing K (S' ∪ Sr)).pow_mem ?_ _)
      · exact intOut_mono Finset.subset_union_right
          (hSr _ (Finset.mem_image.2 ⟨(l, k), by simp [hk], rfl⟩) (hrK l k hk))
      · exact intOut_mono Finset.subset_union_left (hn l)
  -- reindex to `Fin b`
  let eT : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  refine ⟨e, Fintype.card T, fun ν => βof zl (eT.symm ν), fun ν => cT (eT.symm ν), S' ∪ Sr,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hcard : Fintype.card T ≤ 2 * Fintype.card ι * (N + 1) ^ 2 := by
      simp only [T, Fintype.card_prod, Fintype.card_fin]
      nlinarith [Nat.zero_le (Fintype.card ι)]
    have : ((Fintype.card T : ℕ) : ℝ≥0∞) ≤ ((2 * Fintype.card ι * (N + 1) ^ 2 : ℕ) : ℝ≥0∞) := by
      exact_mod_cast hcard
    simpa using this
  · intro ν
    refine mul_mem ?_ (pow_mem (hz _ _) _)
    exact IntermediateField.algebraMap_mem (Ksep K) (⟨_, hrK _ _ (hkI _)⟩ : K)
  · intro ν
    show cT (eT.symm ν) ∈ Sec9Proofs.CstarBasis.cF U K D
    exact pow_mem (hΓ _ _ _) _
  · rw [hrep u zl (fun l => hu l N)]
    exact (Equiv.sum_comp eT.symm (fun t => cT t * dg U (βof zl t))).symm
  · have h := hrep u zl (fun l => hu l N)
    rw [Equiv.sum_comp eT.symm (fun t => cT t * dg U (βof zl t)), ← h]
    exact hmemE
  · rw [hrep uσ (fun l k => σ (zl l k)) (fun l => huσ l N)]
    rw [Equiv.sum_comp eT.symm (fun t => cT t * dg U (σ (βof zl t)))]
    simp only [hσβ]

end EN

section Data

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (p : ℕ) [Fact p.Prime] [CharP Kb p] (w : ℕ) (U : Ultrafilter ℕ)

/-- The coefficient `Γ_{N,i} = ∑_{a ≤ N - i} c_a^{q^{-i}} Y^{q^{-a-i}}` of `z_{-i}` in `u_N`. -/
def GamN (c : ℕ → Kst (Kb := Kb) U) (Y : Kst (Kb := Kb) U) (N i : ℕ) : Kst (Kb := Kb) U :=
  ∑ a ∈ Finset.range (N + 1),
    if a + i ≤ N then qz p w U (-(i : ℤ)) (c a) * qz p w U (-((a + i : ℕ) : ℤ)) Y else 0

/-- `u_N = ∑_{i ≤ N} σ(z_{-i}) Γ_{N,i}` (reordering the triangle of `uTrunc`). -/
theorem uTrunc_eq (G : ProdModule Fq Kb) {K'' : IntermediateField (RatFunc Fq) Kb}
    (σ : Kb ≃ₐ[K''] Kb) (z : Fin G.n → ℤ → Kb) (c : Fin G.n → ℕ → Kst (Kb := Kb) U)
    (Y : Fin G.n → Kst (Kb := Kb) U) (j : Fin G.n) (N : ℕ) :
    uTrunc p w U G σ z c Y j N =
      ∑ i ∈ Finset.range (N + 1), dg U (σ (z j (-(i : ℤ)))) * GamN p w U (c j) (Y j) N i := by
  unfold uTrunc GamN
  have h1 : ∀ a ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (N + 1 - a),
      dg U (σ (z j (-(i : ℤ)))) * qz p w U (-(i : ℤ)) (c j a) * qz p w U (-((a + i : ℕ) : ℤ)) (Y j) =
      ∑ i ∈ Finset.range (N + 1), if a + i ≤ N then dg U (σ (z j (-(i : ℤ)))) *
        (qz p w U (-(i : ℤ)) (c j a) * qz p w U (-((a + i : ℕ) : ℤ)) (Y j)) else 0 := by
    intro a ha
    rw [Sec9Proofs.TruncMLParts.sum_range_ind (N + 1 - a) (N + 1) (by omega)]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : a + i ≤ N
    · rw [if_pos (by omega), if_pos h, mul_assoc]
    · rw [if_neg (by omega), if_neg h]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

end Data

section ZeroMod

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]

theorem isFGPsiModuleIn_zero (ψ : DrinfeldData Fq Kb) (K : IntermediateField (RatFunc Fq) Kb) :
    IsFGPsiModuleIn ψ K {0} := by
  have hM : IsPsiModule ψ ({0} : Set Kb) := ⟨rfl, fun a ha b hb => by
    rw [Set.mem_singleton_iff] at ha hb ⊢; rw [ha, hb, add_zero], fun a x hx => by
    rw [Set.mem_singleton_iff] at hx ⊢; rw [hx]
    exact ZilberPinkLowDim.Infra.TorsionExponent.psiAct_zero ψ a⟩
  refine ⟨fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact K.zero_mem, hM, ∅, ?_⟩
  ext y
  constructor
  · intro hy
    rw [Set.mem_singleton_iff.1 hy]
    exact Set.mem_sInter.2 fun M hMm => hMm.1.1
  · intro hy
    exact Set.mem_sInter.1 hy _ ⟨hM, by simp⟩

end ZeroMod

section Final

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (p : ℕ) [Fact p.Prime] [CharP Kb p] [PerfectRing Kb p] (U : Ultrafilter ℕ)

local notation "hS" => ZilberPink.Infra.FFHeight.stdHeight Fq Kb

/-- **Truncation data and the representation of `e_N`** (paper l. 352-357, from `truncML_proof`
applied coordinatewise: `u_{l,N} = ∑ z_{l,-i} c^{q^{-i}} Y^{q^{-a-i}}`, `σu_{l,N}` the same with
`σ(z_{l,-i})`; for `l_N ≥ N` with `c^{p^{l_N}} ∈ K` for the coefficients `c` of the `R_{l,N}`,
`e_N^{p^{l_N}} = ∑_ν c_ν β_ν` with `β_ν = c^{p^{l_N}} z_{l,-i}^{p^{m + l_N}} ∈ K^sep`, `c_ν ∈ C^*`,
`b_N = O((N+1)^2)` terms, and the same `c_ν` give `(σe_N)^{p^{l_N}} = ∑_ν c_ν σ(β_ν)`). -/
theorem trunc_struct (w : ℕ) (hq : Fintype.card Fq = p ^ w) (M : ℕ → ℝ) (hU : UltraSetting U M)
    (G : ProdModule Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (Zc : Fin G.cd.ℓ → ℤ → Kb) (hZc : ∀ lam, IsAdmissibleSeries (G.cd.ψ lam) K (Zc lam))
    {ι : Type} [Fintype ι] (blk : ι → Fin G.cd.ℓ) (Λ : ι → Set Kb)
    (hΛ : ∀ l, IsFGPsiModuleIn (G.cd.ψ (blk l)) K (Λ l))
    (x : ι → Kst (Kb := Kb) U) (hx : ∀ l, x l ∈ upowOf U (Λ l))
    (hxh : ∀ l, hgt (Fq := Fq) U M (x l) < ⊤)
    (R : ι → LF p Kb) (hRK : ∀ l k, (R l).coeff k ∈ perfSet Fq Kb p K)
    (σ : Kb ≃ₐ[K] Kb) (hσ : IsWeilDeg Fq σ 0) :
    ∃ (t₀ : Kb) (ht₀ : IsSeparating Fq K t₀) (D : HasseStr ℤ (Ksep K))
      (hD : D.IsTaylor (algebraMap K (Ksep K) ⟨t₀, ht₀.1⟩))
      (u uσ : ι → ℕ → Kst (Kb := Kb) U) (Cx Cb : ℝ≥0∞), Cx ≠ ⊤ ∧ Cb ≠ ⊤ ∧
      (∀ l N, frakH hS M U (x l - u l N) ≤ Cx * ((p : ℝ≥0∞) ^ N)⁻¹) ∧
      (∀ l, TendstoInCompletion hS M U (uσ l)
        (fun _ : Fin 1 => embedL p w (Kst (Kb := Kb) U) (rho p w (Zc (blk l)) σ 0))
        (fun _ => x l)) ∧
      ∀ N : ℕ, ∃ (e b : ℕ) (β : Fin b → Kb) (c : Fin b → Kst (Kb := Kb) U)
        (S : Finset (ValuationSubring K)),
        (b : ℝ≥0∞) ≤ Cb * ((N : ℝ≥0∞) + 1) ^ 2 ∧ (∀ ν, β ν ∈ Ksep K) ∧
        (∀ ν, c ν ∈ Cstar U K D) ∧
        eN p U R u N ^ (p ^ e) = ∑ ν, c ν * dg U (β ν) ∧
        ∑ ν, c ν * dg U (β ν) ∈ upowOf U {y : Kb | ∃ hy : y ∈ K, PolesIn K S ⟨y, hy⟩} ∧
        eN p U R uσ N ^ (p ^ e) = ∑ ν, c ν * dg U (σ (β ν)) := by
  classical
  have hM := hU.2.1
  obtain ⟨t₀, ht₀, D, hD⟩ := Sec9Algind.exists_separating_taylor K hK.1
  choose jl hjl using fun l => G.cd.cls_surj (blk l)
  let Λ' : ι → Fin G.n → Set Kb := fun l j => if j = jl l then Λ l else {0}
  let x' : ι → Fin G.n → Kst (Kb := Kb) U := fun l j => if j = jl l then x l else 0
  have hΛ' : ∀ l j, IsFGPsiModuleIn (G.cd.ψ (G.cd.cls j)) K (Λ' l j) := by
    intro l j
    by_cases h : j = jl l
    · simp only [Λ', if_pos h]; rw [h, hjl l]; exact hΛ l
    · simp only [Λ', if_neg h]; exact isFGPsiModuleIn_zero _ K
  have hx' : ∀ l j, x' l j ∈ upowOf U (Λ' l j) := by
    intro l j
    by_cases h : j = jl l
    · simp only [x', Λ', if_pos h]; exact hx l
    · simp only [x', Λ', if_neg h]
      exact ⟨0, (map_zero _).symm, Eventually.of_forall fun _ => rfl⟩
  have hxh' : ∀ l j, hgt (Fq := Fq) U M (x' l j) < ⊤ := by
    intro l j
    by_cases h : j = jl l
    · simp only [x', if_pos h]; exact hxh l
    · simp only [x', if_neg h]
      rw [show hgt (Fq := Fq) U M (0 : Kst (Kb := Kb) U) = 0 from
        Sec9Proofs.frakH_zero (Fq := Fq) U M]
      exact ENNReal.zero_lt_top
  choose Y c hTr using fun l => Sec9Proofs.TruncMLParts.truncML_proof p w U M G hq hU hG hmax K hK
    t₀ ht₀ D hD Zc hZc (Λ' l) (hΛ' l) (x' l) (hx' l) (hxh' l)
  simp only [TruncML] at hTr
  have hd1 := fun l => (hTr l).1
  have hi1 := fun l => (hTr l).2.2.1
  have hpol := fun l => (hTr l).2.2.2.1
  choose Sp hSp1 hSp2 using hpol
  have hi3 := fun l => (hTr l).2.2.2.2.1
  have hii1 := fun l => (hTr l).2.2.2.2.2.1
  have hii2 := fun l => (hTr l).2.2.2.2.2.2.1
  have hiii := fun l => (hTr l).2.2.2.2.2.2.2.2
  set z : Fin G.n → ℤ → Kb := fun j => Zc (G.cd.cls j) with hzdef
  set u : ι → ℕ → Kst (Kb := Kb) U := fun l N =>
    uTrunc p w U G (AlgEquiv.refl : Kb ≃ₐ[K] Kb) z (c l) (Y l) (jl l) N with hudef
  set uσ : ι → ℕ → Kst (Kb := Kb) U := fun l N => uTrunc p w U G σ z (c l) (Y l) (jl l) N
    with huσdef
  have hx'l : ∀ l, x' l (jl l) = x l := fun l => if_pos rfl
  have hzl : ∀ l, z (jl l) = Zc (blk l) := fun l => by simp only [hzdef, hjl l]
  -- (a)
  set Cx : ℝ≥0∞ := ∑ l, hgt (Fq := Fq) U M (Y l (jl l)) with hCx
  have hCxtop : Cx ≠ ⊤ := ENNReal.sum_ne_top.2 fun l _ => ((hd1 l (jl l)).2).ne
  have hq2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  have hq1 : (1 : ℝ≥0∞) ≤ (Fintype.card Fq : ℝ≥0∞) - 1 := by
    rw [← Nat.cast_one, ← ENNReal.natCast_sub]
    exact_mod_cast (by omega : 1 ≤ Fintype.card Fq - 1)
  have hpq : ∀ N : ℕ, ((Fintype.card Fq : ℝ≥0∞) ^ N)⁻¹ ≤ ((p : ℝ≥0∞) ^ N)⁻¹ := by
    intro N
    refine ENNReal.inv_le_inv.2 (pow_le_pow_left₀ zero_le ?_ N)
    have hw : 1 ≤ w := by
      rcases Nat.eq_zero_or_pos w with h | h
      · rw [h, pow_zero] at hq; omega
      · exact h
    have : p ≤ Fintype.card Fq := by
      rw [hq]; exact Nat.le_self_pow (by omega) p
    exact_mod_cast this
  have ha : ∀ l N, frakH hS M U (x l - u l N) ≤ Cx * ((p : ℝ≥0∞) ^ N)⁻¹ := by
    intro l N
    have h := hi3 l (jl l) N
    rw [hx'l] at h
    refine h.trans ?_
    refine (ENNReal.div_le_of_le_mul (b := hgt (Fq := Fq) U M (Y l (jl l)) *
      ((Fintype.card Fq : ℝ≥0∞) ^ N)⁻¹) (le_mul_of_one_le_right' hq1)).trans ?_
    · refine mul_le_mul' ?_ (hpq N)
      exact Finset.single_le_sum (f := fun l => hgt (Fq := Fq) U M (Y l (jl l)))
        (fun _ _ => zero_le) (Finset.mem_univ l)
  -- (b)
  have hb : ∀ l, TendstoInCompletion hS M U (uσ l)
      (fun _ : Fin 1 => embedL p w (Kst (Kb := Kb) U) (rho p w (Zc (blk l)) σ 0)) (fun _ => x l) := by
    intro l
    have h := ((hiii l) σ hσ).2 (jl l)
    rw [hx'l, hjl l] at h
    exact h
  -- the `Γ`
  set Γ : ι → ℕ → ℕ → Kst (Kb := Kb) U := fun l N i => GamN p w U (c l (jl l)) (Y l (jl l)) N i
    with hΓdef
  have hΓ : ∀ l N i, Γ l N i ∈ Cstar U K D := by
    intro l N i
    show GamN p w U (c l (jl l)) (Y l (jl l)) N i ∈ Sec9Proofs.CstarBasis.cF U K D
    unfold GamN
    refine Subfield.sum_mem _ fun a _ => ?_
    split_ifs
    · exact Subfield.mul_mem _ (hii1 l (jl l) a i) (hii2 l (jl l) (a + i))
    · exact Subfield.zero_mem _
  have hz : ∀ l m, Zc (blk l) m ∈ Ksep K := fun l m =>
    mem_separableClosure_iff.2 ((hZc (blk l)).2.2.1 m)
  have hu : ∀ l N, u l N = ∑ i ∈ Finset.range (N + 1), dg U (Zc (blk l) (-(i : ℤ))) * Γ l N i := by
    intro l N
    rw [hudef]; dsimp only; rw [uTrunc_eq, hzl]; rfl
  have huσ : ∀ l N, uσ l N =
      ∑ i ∈ Finset.range (N + 1), dg U (σ (Zc (blk l) (-(i : ℤ)))) * Γ l N i := by
    intro l N
    rw [huσdef]; dsimp only; rw [uTrunc_eq, hzl]
  -- poles
  choose SΛ hSΛ1 hSΛ2 hSΛ3 using fun l =>
    Sec9Proofs.TruncMLParts.exists_poleSet G K hK (Λ' l) (hΛ' l)
  set S' : Finset (ValuationSubring K) := Finset.univ.biUnion fun l => Sp l ∪ SΛ l with hS'
  have hsub1 : ∀ l, Sp l ⊆ S' := fun l y hy =>
    Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, Finset.mem_union_left _ hy⟩
  have hsub2 : ∀ l, SΛ l ⊆ S' := fun l y hy =>
    Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, Finset.mem_union_right _ hy⟩
  have huS : ∀ l N, u l N ∈ upowOf U {y | IntOut K S' y} := by
    intro l N
    obtain ⟨a, ha, hae⟩ := hx l
    obtain ⟨b, hb, hbe⟩ := hSp2 l (jl l) N
    rw [hx'l] at hb
    refine ⟨a - b, ?_, ?_⟩
    · rw [map_sub, ← ha, ← hb]
      ring
    · filter_upwards [hae, hbe] with n hn1 hn2
      show IntOut K S' (a n - b n)
      refine (intRing K S').sub_mem ?_ ?_
      · refine intOut_mono (hsub2 l) (hSΛ2 l (jl l) _ ?_)
        simp only [Λ', if_pos rfl]
        exact hn1
      · exact intOut_mono (hsub1 l) hn2
  refine ⟨t₀, ht₀, D, hD, u, uσ, Cx, 2 * Fintype.card ι, hCxtop, ENNReal.mul_ne_top (by simp) (ENNReal.natCast_ne_top _), ha, hb, fun N => ?_⟩
  exact eN_struct p U K hK.1 D σ R hRK (fun l m => Zc (blk l) m) hz u uσ Γ hΓ hu huσ S' huS N

end Final

end

end ZilberPinkCurves.Indep
