module

public import DrinfeldZilberPinkCurves.Infra.IndepRel
public import DrinfeldZilberPinkCurves.Infra.QuotGeom
public import DrinfeldZilberPinkCurves.Infra.QuotCurve
public import DrinfeldZilberPinkLowDim.Infra.AdditiveVanishing
public import DrinfeldZilberPinkLowDim.Infra.TwistedBridge
public import DrinfeldZilberPinkLowDim.Proofs.Sec9Algind
public import DrinfeldZilberPinkLowDim.Proofs.Optimal

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-!
# The `𝒟`-line argument of `lem:quotient` (leaf D-QUOT)

Manuscript l. 386: if `C' ⊆ c + L'` for a one-dimensional connected algebraic subgroup `L'`, then
all entries of `u` lie in one left `𝒟`-line, against the `𝒟`-independence of `u` and `s ≥ 2`.

Route (simpler than parametrizing `L'` by `𝔾_a`): pick a coordinate `k₀` that is not identically
zero on `L'`. For each other coordinate `k`, the image of `L'` in `𝔾_a^2` under `(v_{k₀}, v_k)` is a
proper algebraic subgroup, so a nonzero additive polynomial `P_k(X) + Q_k(Y)` vanishes on it
(`AdditiveVanishing`), and `Q_k ≠ 0` because `v_{k₀}` takes infinitely many values on `L'`. Then
`P_k [z_{k₀}] + Q_k [z_k] = [const]` in `𝒦`, with `𝔥 = 0` on the right, and eliminating the `[z_k]`
from the rows `A'_l[z] = u_l` in the skew field `𝒟 = k̄((τ_0^{-1}))` gives `u_l = R_l [z_{k₀}]`, hence
a nonzero relation among two entries of `u`.
-/

universe v w

namespace ZilberPinkCurves.QuotLine

open DenisAxSchanuel WeakZilberPink ZilberPink ZilberPinkLowDim ZilberPinkLowDim.Sec5 ZilberPinkLowDim.Sec9Draft Filter
  MvPolynomial
open scoped ENNReal Topology

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-! ## 1. Additive relations between two coordinates of a one-dimensional subgroup -/

section Geom

variable (p : ℕ) [Fact p.Prime] [CharP Kb p]

/-- The `p`-polynomial `∑_{i < N} c_i a^{p^i}`. -/
def pEval (N : ℕ) (c : ℕ → Kb) (a : Kb) : Kb := ∑ i ∈ Finset.range N, c i * a ^ p ^ i

/-- A nonzero `p`-polynomial has finitely many zeros. -/
theorem pEval_zeros_finite (N : ℕ) (c : ℕ → Kb) (hc : ∃ i < N, c i ≠ 0) :
    {a : Kb | pEval p N c a = 0}.Finite := by
  classical
  obtain ⟨i₀, hi₀, hc0⟩ := hc
  set P : Polynomial Kb := ∑ i ∈ Finset.range N, Polynomial.C (c i) * Polynomial.X ^ (p ^ i) with hP
  have hinj : Function.Injective (fun i : ℕ => p ^ i) :=
    Nat.pow_right_injective (Fact.out : p.Prime).two_le
  have hcoeff : P.coeff (p ^ i₀) = c i₀ := by
    rw [hP, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single i₀]
    · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    · intro i _ hi
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (fun h => hi (hinj h.symm))]
    · intro h; exact absurd (Finset.mem_range.2 hi₀) h
  have hP0 : P ≠ 0 := fun h => hc0 (by rw [← hcoeff, h, Polynomial.coeff_zero])
  refine (Polynomial.finite_setOfPred_isRoot hP0).subset fun a ha => ?_
  show P.IsRoot a
  rw [Polynomial.IsRoot, hP, Polynomial.eval_finsetSum]
  simpa [pEval] using ha

/-- On a one-dimensional connected subgroup on which `v_{k₀}` is not identically `0`, a nonzero
`p`-polynomial in `v_{k₀}` does not vanish identically. -/
theorem not_forall_pEval {m : ℕ} (L' : Set (Fin m → Kb)) (hL : IsConnAlgSubgroup L')
    (hd : varDim L' = 1) (k₀ : Fin m) (v₀ : Fin m → Kb) (hv₀ : v₀ ∈ L') (hv₀k : v₀ k₀ ≠ 0)
    (N : ℕ) (c : ℕ → Kb) (hc : ∃ i < N, c i ≠ 0) :
    ¬ ∀ v ∈ L', pEval p N c (v k₀) = 0 := by
  classical
  intro hall
  have hirr : IsIrred L' := ⟨hL.1.closed, hL.2⟩
  have hroots := pEval_zeros_finite p N c hc
  have hfin : ∀ r : Kb, {y | y ∈ L' ∧ eval y (X k₀ - C r : MvPolynomial (Fin m) Kb) = 0}.Finite := by
    intro r
    refine ZilberPinkLowDim.Sec9Wiring.curve_inter_finite hirr hd _ fun h => ?_
    have h0 := h 0 hL.1.zero_mem
    simp only [eval_sub, eval_X, eval_C, Pi.zero_apply, zero_sub, neg_eq_zero] at h0
    have h1 := h v₀ hv₀
    simp only [eval_sub, eval_X, eval_C, h0, sub_zero] at h1
    exact hv₀k h1
  have hLfin : L'.Finite := by
    refine (hroots.biUnion fun r _ => hfin r).subset fun y hy => ?_
    refine Set.mem_iUnion₂.2 ⟨y k₀, hall y hy, hy, ?_⟩
    simp
  have := QuotCurve.eq_singleton_of_finite hirr hLfin hL.1.zero_mem
  rw [this] at hv₀
  exact hv₀k (by rw [show v₀ = 0 from hv₀]; rfl)

/-- **Additive relations on a one-dimensional subgroup.** For a one-dimensional connected algebraic
subgroup `L' ⊆ 𝔾_a^m` there is a coordinate `k₀` such that for every `k ≠ k₀` there are
`p`-polynomials `P, Q` with `Q ≠ 0` and `P(v_{k₀}) + Q(v_k) = 0` on `L'`. -/
theorem line_rel {m : ℕ} (L' : Set (Fin m → Kb)) (hL : IsConnAlgSubgroup L')
    (hd : varDim L' = 1) :
    ∃ k₀ : Fin m, ∀ k, k ≠ k₀ → ∃ (N : ℕ) (P Q : ℕ → Kb), (∃ i < N, Q i ≠ 0) ∧
      ∀ v ∈ L', pEval p N P (v k₀) + pEval p N Q (v k) = 0 := by
  classical
  have : Infinite Kb := IsAlgClosed.instInfinite
  -- a nonzero point
  obtain ⟨v₀, hv₀, hv₀0⟩ : ∃ v₀ ∈ L', v₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hL0 : L' = {0} := Set.eq_singleton_iff_unique_mem.2 ⟨hL.1.zero_mem, hcon⟩
    rw [hL0, OptimalProofs.varDim_singleton] at hd
    exact absurd hd (by decide)
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.1 hv₀0
  refine ⟨k₀, fun k _ => ?_⟩
  set P2 : Fin 2 → MvPolynomial (Fin m) Kb := ![X k₀, X k] with hP2
  set H : Set (Fin 2 → Kb) := WeakZilberPink.polyMap P2 '' L' with hH
  have hHv : ∀ v, WeakZilberPink.polyMap P2 v = ![v k₀, v k] := by
    intro v; funext j; fin_cases j <;> simp [WeakZilberPink.polyMap, hP2]
  -- a nonzero polynomial vanishing on `H`
  obtain ⟨g, hg0, hg⟩ : ∃ g : MvPolynomial (Fin 2) Kb, g ≠ 0 ∧ ∀ v ∈ H, eval v g = 0 := by
    by_contra hcon
    push Not at hcon
    have hbot : vanishingIdeal Kb H = ⊥ := by
      ext g
      simp only [mem_vanishingIdeal_iff, Ideal.mem_bot]
      constructor
      · intro h
        by_contra hne
        obtain ⟨v, hv, hv'⟩ := hcon g hne
        exact hv' (h v hv)
      · rintro rfl v _; simp
    have h1 := QuotGeom.varDim_image_le P2 hL.2
    have h2 : varDim H = (2 : WithBot ℕ∞) := by
      have := ZilberPinkLowDim.Sec9Wiring.varDim_univ' (Kb := Kb) (m := 2)
      unfold varDim at this ⊢
      rw [hbot, ← ZilberPinkLowDim.Sec9Wiring.vanishingIdeal_univ']
      exact_mod_cast this
    rw [← hH, h2, hd] at h1
    exact absurd h1 (by decide)
  have h0H : (0 : Fin 2 → Kb) ∈ H := ⟨0, hL.1.zero_mem, by rw [hHv]; funext j; fin_cases j <;> rfl⟩
  have haddH : ∀ v ∈ H, ∀ v' ∈ H, v + v' ∈ H := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    refine ⟨a + b, hL.1.add_mem a ha b hb, ?_⟩
    rw [hHv, hHv, hHv]; funext j; fin_cases j <;> simp
  obtain ⟨f, hf0, hfH, hfadd⟩ :=
    AdditiveVanishing.exists_additive_of_vanishing H h0H haddH g hg0 hg
  obtain ⟨N, c, hfc⟩ := AdditiveVanishing.eq_sum_pow_of_additive p f hfadd
  have hev : ∀ a b : Kb, eval ![a, b] f = pEval p N (c 0) a + pEval p N (c 1) b := by
    intro a b
    rw [hfc]
    simp [pEval, Fin.sum_univ_two]
  refine ⟨N, c 0, c 1, ?_, fun v hv => ?_⟩
  · by_contra hQ
    push Not at hQ
    have hP : ∃ i < N, c 0 i ≠ 0 := by
      by_contra hP
      push Not at hP
      apply hf0
      rw [hfc]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i hi => ?_
      fin_cases j
      · simp [hP i (Finset.mem_range.1 hi)]
      · simp [hQ i (Finset.mem_range.1 hi)]
    refine not_forall_pEval p L' hL hd k₀ v₀ hv₀ hk₀ N (c 0) hP fun v hv => ?_
    have h := hfH (WeakZilberPink.polyMap P2 v) ⟨v, hv, rfl⟩
    rw [hHv, hev] at h
    have hQ0 : pEval p N (c 1) (v k) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [hQ i (Finset.mem_range.1 hi)]
    rwa [hQ0, add_zero] at h
  · have h := hfH (WeakZilberPink.polyMap P2 v) ⟨v, hv, rfl⟩
    rwa [hHv, hev] at h

end Geom

/-! ## 2. `p`-polynomials as elements of `𝒟` -/

section Series

variable (p : ℕ) [Fact p.Prime] [CharP Kb p] [PerfectRing Kb p] (U : Ultrafilter ℕ)

/-- The `p`-polynomial `∑_{i < N} c_i τ_0^i ∈ 𝒟 = k̄((τ_0^{-1}))`. -/
def pS (N : ℕ) (c : ℕ → Kb) : LF p Kb :=
  skewOf (fun k : ℤ => if 0 ≤ k ∧ k < N then c k.toNat else 0)

theorem pS_coeff (N : ℕ) (c : ℕ → Kb) :
    (pS p N c).coeff = fun k : ℤ => if 0 ≤ k ∧ k < N then c k.toNat else 0 :=
  Sec9Algind.skewOf_coeff _ (Sec9Algind.bddAbove_support_of_le _ N fun k hk => by
    rw [if_neg (by omega)])

theorem pS_ne_zero (N : ℕ) (c : ℕ → Kb) (hc : ∃ i < N, c i ≠ 0) : pS p N c ≠ 0 := by
  obtain ⟨i, hi, hci⟩ := hc
  intro h
  have := congrFun (pS_coeff p N c) (i : ℤ)
  rw [h, if_pos ⟨by omega, by omega⟩, Int.toNat_natCast] at this
  exact hci (by rw [← this]; rfl)

/-- The partial sums of `pS N c` applied to `[a]` are `[∑ c_i a^{p^i}]` from `N` on. -/
theorem trunc_pS (N : ℕ) (c : ℕ → Kb) (a : ℕ → Kb) (T : ℕ) (hT : N ≤ T) :
    truncApply (Indep.dgL p U (pS p N c)) T (Ultraproduct.mk U (fun _ : ℕ => Kb) a) =
      Ultraproduct.mk U (fun _ : ℕ => Kb) (fun n => pEval p N c (a n)) := by
  classical
  have himg : (Finset.range N).image (fun i : ℕ => (i : ℤ)) ⊆ Finset.Icc (-(T : ℤ)) T := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc]; omega
  unfold truncApply
  rw [← Finset.sum_subset himg, Finset.sum_image (fun i _ j _ h => by exact_mod_cast h)]
  · have hfun : (fun n => pEval p N c (a n)) =
        ∑ i ∈ Finset.range N, (fun n => c i * a n ^ p ^ i) := by
      funext n; simp [pEval, Finset.sum_apply]
    rw [hfun, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Indep.dgL_coeff, pS_coeff]
    simp only
    rw [if_pos ⟨by omega, by simpa using hi⟩, Int.toNat_natCast,
      zpow_natCast, frob_pow_apply, Ultraproduct.algebraMap_eq, ← map_pow, ← map_mul]
    rfl
  · intro k _ hk
    rw [Indep.dgL_coeff, pS_coeff]
    simp only
    rw [if_neg, map_zero, zero_mul]
    rintro ⟨h0, hN⟩
    exact hk (Finset.mem_image.2 ⟨k.toNat, Finset.mem_range.2 (by omega), by omega⟩)

end Series

/-! ## 3. Relations in `\widehat{𝓜}` and the elimination -/

section Elim

variable (p : ℕ) [Fact p.Prime] [CharP Kb p] [PerfectRing Kb p] (U : Ultrafilter ℕ) (M : ℕ → ℝ)

theorem truncApply_zero' (N : ℕ) (z : Kst (Kb := Kb) U) :
    truncApply (0 : LL p U (Kb := Kb)) N z = 0 := by
  simp [truncApply]

theorem rel_zero {ι : Type*} [Fintype ι] (x : ι → Kst (Kb := Kb) U) :
    Indep.Rel Fq p U M x 0 := by
  unfold Indep.Rel IsZeroInCompl
  have h : ∀ N, ∑ l, truncApply (Indep.dgL p U ((0 : ι → LF p Kb) l)) N (x l) = 0 := by
    intro N; simp [truncApply]
  simp only [h, Sec9Proofs.frakH_zero (Fq := Fq) U M]
  exact tendsto_const_nhds

theorem rel_add (hU : UltraSetting U M) {ι : Type*} [Fintype ι] (x : ι → Kst (Kb := Kb) U)
    (R S : ι → LF p Kb) (hR : Indep.Rel Fq p U M x R) (hS : Indep.Rel Fq p U M x S) :
    Indep.Rel Fq p U M x (R + S) := by
  have := Indep.rel_sub p U M hU x R (0 - S) hR (Indep.rel_sub p U M hU x 0 S (rel_zero p U M x) hS)
  rwa [zero_sub, sub_neg_eq_add] at this

theorem rel_sum (hU : UltraSetting U M) {ι κ : Type*} [Fintype ι] (x : ι → Kst (Kb := Kb) U)
    (t : Finset κ) (F : κ → ι → LF p Kb) (hF : ∀ k ∈ t, Indep.Rel Fq p U M x (F k)) :
    Indep.Rel Fq p U M x (∑ k ∈ t, F k) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using rel_zero p U M x
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact rel_add p U M hU x _ _ (hF a (Finset.mem_insert_self a t))
      (ih fun k hk => hF k (Finset.mem_insert_of_mem hk))

theorem pEval_sub (N : ℕ) (c : ℕ → Kb) (a b : Kb) :
    pEval p N c (a - b) = pEval p N c a - pEval p N c b := by
  simp [pEval, sub_pow_char_pow, mul_sub, Finset.sum_sub_distrib]

theorem dgL_injective : Function.Injective (Indep.dgL p U (Kb := Kb)) := by
  intro f g h
  ext k
  have := congrArg (fun F : LL p U (Kb := Kb) => F.coeff k) h
  simp only [Indep.dgL_coeff] at this
  exact (algebraMap Kb (Kst (Kb := Kb) U)).injective this

theorem isInDL_dgL (f : LF p Kb) : IsInDL p U (Indep.dgL p U f) :=
  fun k => ⟨f.coeff k, by rw [Indep.dgL_coeff]; rfl⟩

end Elim

/-! ## 4. The two kinds of relations -/

section Rels

variable (p : ℕ) [Fact p.Prime] [CharP Kb p] [PerfectRing Kb p] (w : ℕ) (U : Ultrafilter ℕ)
  (M : ℕ → ℝ)

/-- The row `ψ(b)` of a row of `G'` over `E_{λ,∞}`, read in `𝒟`. -/
def rowLF (G' : ProdModule Fq Kb) {lam : Fin G'.cd.ℓ} (b : G'.Idx lam → Einf G' lam)
    (k : Fin G'.n) : LF p Kb :=
  if hj : G'.cd.cls k = lam then embedL p w Kb (skewOf (Sec5.thetaCoeff G' (b ⟨k, hj⟩))) else 0

theorem dgL_rowLF (G' : ProdModule Fq Kb) {lam : Fin G'.cd.ℓ} (b : G'.Idx lam → Einf G' lam)
    (k : Fin G'.n) : Indep.dgL p U (rowLF p w G' b k) = rowLL p w U G' b k := by
  unfold rowLF rowLL thetaL
  split_ifs
  · exact Indep.dgL_embedL p U w _
  · exact map_zero _

/-- `A'_l[z] = u_l` as a relation on `([z], u)`. -/
theorem rel_row (G' : ProdModule Fq Kb) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (blk' : ι → Fin G'.cd.ℓ) (A' : ∀ l, G'.Idx (blk' l) → Einf G' (blk' l))
    (zq : ℕ → Fin G'.n → Kb) (xs : ι → ℕ → Kb) (l : ι)
    (h : RowEqU p w U M G' (A' l) zq (xs l)) :
    Indep.Rel Fq p U M (Sum.elim (uPt U G' zq) (fun l => uSeq U (xs l)))
      (Sum.elim (rowLF p w G' (A' l)) (fun l' => if l' = l then -1 else 0)) := by
  unfold RowEqU IsZeroInCompl at h
  unfold Indep.Rel IsZeroInCompl
  refine h.congr fun N => ?_
  congr 1
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Sum.elim_inl, dgL_rowLF]
  · rw [Fintype.sum_unique, Finset.sum_eq_single l]
    · simp
    · intro l' _ hl'
      simp [hl', truncApply]
    · intro h; exact absurd (Finset.mem_univ l) h

/-- `P(z_{k₀}) + Q(z_k) = const` as a relation on `([z], u)`. -/
theorem rel_line (hU : UltraSetting U M) {m : ℕ} {ι : Type*} [Fintype ι]
    (zq : ℕ → Fin m → Kb) (xs : ι → ℕ → Kb) (k₀ k : Fin m) (hk : k ≠ k₀) (N : ℕ)
    (P Q : ℕ → Kb) (c : Fin m → Kb) (L' : Set (Fin m → Kb))
    (hrel : ∀ v ∈ L', pEval p N P (v k₀) + pEval p N Q (v k) = 0)
    (hz : ∀ i, zq i ∈ transl c L') :
    Indep.Rel Fq p U M (Sum.elim (fun k' => Ultraproduct.mk U (fun _ : ℕ => Kb) (fun i => zq i k'))
        (fun l => uSeq U (xs l)))
      (Sum.elim (fun k' => if k' = k₀ then pS p N P else if k' = k then pS p N Q else 0) 0) := by
  classical
  set d : Kb := pEval p N P (c k₀) + pEval p N Q (c k) with hd
  have hpt : ∀ i, pEval p N P (zq i k₀) + pEval p N Q (zq i k) = d := by
    intro i
    obtain ⟨v, hv, hvz⟩ := hz i
    have h := hrel v hv
    have hv' : v = zq i - c := by rw [← hvz]; simp
    rw [hv', Pi.sub_apply, Pi.sub_apply, pEval_sub, pEval_sub] at h
    rw [hd]; linear_combination h
  unfold Indep.Rel IsZeroInCompl
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with T hT
  rw [Fintype.sum_sum_type]
  have hterm : ∀ k', truncApply (Indep.dgL p U (Sum.elim (fun k' => if k' = k₀ then pS p N P else
        if k' = k then pS p N Q else 0) (0 : ι → LF p Kb) (Sum.inl k'))) T
        (Sum.elim (fun k' => Ultraproduct.mk U (fun _ : ℕ => Kb) (fun i => zq i k'))
          (fun l => uSeq U (xs l)) (Sum.inl k')) =
      (if k' = k₀ then Ultraproduct.mk U (fun _ : ℕ => Kb) (fun i => pEval p N P (zq i k₀)) else 0) +
      (if k' = k then Ultraproduct.mk U (fun _ : ℕ => Kb) (fun i => pEval p N Q (zq i k)) else 0) := by
    intro k'
    simp only [Sum.elim_inl]
    by_cases h0 : k' = k₀
    · subst h0
      rw [if_pos rfl, if_pos rfl, if_neg (Ne.symm hk), add_zero, trunc_pS p U N P _ T hT]
    · by_cases h1 : k' = k
      · subst h1
        rw [if_neg h0, if_pos rfl, if_neg h0, if_pos rfl, zero_add, trunc_pS p U N Q _ T hT]
      · rw [if_neg h0, if_neg h1, if_neg h0, if_neg h1, add_zero, map_zero, truncApply_zero']
  rw [Finset.sum_congr rfl fun k' _ => hterm k', Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq', if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]
  have h2 : ∑ l : ι, truncApply (Indep.dgL p U ((0 : ι → LF p Kb) l)) T (uSeq U (xs l)) = 0 := by
    simp [truncApply]
  simp only [Sum.elim_inr]
  rw [h2, add_zero, ← map_add]
  have : (fun i => pEval p N P (zq i k₀)) + (fun i => pEval p N Q (zq i k)) = fun _ => d := by
    funext i; exact hpt i
  rw [this]
  exact (Sec9Proofs.frakH_diag (Fq := Fq) U M hU.1 hU.2.2 d).symm

end Rels

/-! ## 5. The `𝒟`-line argument -/

section Main

variable (p : ℕ) [Fact p.Prime] [CharP Kb p] [PerfectRing Kb p] (w : ℕ) (U : Ultrafilter ℕ)
  (M : ℕ → ℝ)

/-- **The `𝒟`-line argument** (manuscript l. 386). If the points `z_i` lie in a coset of a
one-dimensional connected algebraic subgroup, the entries of `u` satisfy a nonzero relation over
`𝒟`, against `hD`. -/
theorem no_line (hU : UltraSetting U M) (G' : ProdModule Fq Kb) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hι : 2 ≤ Fintype.card ι)
    (blk' : ι → Fin G'.cd.ℓ) (A' : ∀ l, G'.Idx (blk' l) → Einf G' (blk' l))
    (zq : ℕ → Fin G'.n → Kb) (hzh : ∀ k, hgt (Fq := Fq) U M (uPt U G' zq k) < ⊤)
    (xs : ι → ℕ → Kb) (hxs : ∀ l, hgtSeq (Fq := Fq) U M (xs l) < ⊤)
    (hrow : ∀ l, RowEqU p w U M G' (A' l) zq (xs l))
    (hD : ∀ R : ι → LL p U (Kb := Kb), (∀ l, IsInDL p U (R l)) →
        IsZeroInCompl (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U R
          (fun l => uSeq U (xs l)) → R = 0) :
    ∀ (c : Fin G'.n → Kb) (L' : Set (Fin G'.n → Kb)), IsConnAlgSubgroup L' → varDim L' = 1 →
      ¬ ∀ i, zq i ∈ transl c L' := by
  classical
  intro c L' hL hd hz
  set X : Fin G'.n ⊕ ι → Kst (Kb := Kb) U := Sum.elim (uPt U G' zq) (fun l => uSeq U (xs l))
    with hX
  have hXh : ∀ j, hgt (Fq := Fq) U M (X j) < ⊤ := by
    rintro (k | l)
    · exact hzh k
    · exact hxs l
  obtain ⟨k₀, hk₀⟩ := line_rel p L' hL hd
  have hk' : ∀ k, ∃ (N : ℕ) (P Q : ℕ → Kb), (k ≠ k₀ → ∃ i < N, Q i ≠ 0) ∧
      (k ≠ k₀ → ∀ v ∈ L', pEval p N P (v k₀) + pEval p N Q (v k) = 0) := by
    intro k
    by_cases hk : k = k₀
    · exact ⟨0, 0, 0, fun h => absurd hk h, fun h => absurd hk h⟩
    · obtain ⟨N, P, Q, h1, h2⟩ := hk₀ k hk
      exact ⟨N, P, Q, fun _ => h1, fun _ => h2⟩
  choose N P Q hQ hrel using hk'
  set Q' : Fin G'.n → LF p Kb := fun k => pS p (N k) (Q k) with hQ'
  have hQ'0 : ∀ k, k ≠ k₀ → Q' k ≠ 0 := fun k hk => pS_ne_zero p (N k) (Q k) (hQ k hk)
  set lineRel : Fin G'.n → Fin G'.n ⊕ ι → LF p Kb := fun k =>
    Sum.elim (fun k' => if k' = k₀ then pS p (N k) (P k) else if k' = k then Q' k else 0) 0
    with hlineRel
  have hline : ∀ k, k ≠ k₀ → Indep.Rel Fq p U M X (lineRel k) := fun k hk =>
    rel_line p U M hU zq xs k₀ k hk (N k) (P k) (Q k) c L' (hrel k hk) hz
  set rowRel : ι → Fin G'.n ⊕ ι → LF p Kb := fun l =>
    Sum.elim (rowLF p w G' (A' l)) (fun l' => if l' = l then -1 else 0) with hrowRel
  have hrowR : ∀ l, Indep.Rel Fq p U M X (rowRel l) := fun l =>
    rel_row p w U M G' blk' A' zq xs l (hrow l)
  set newRel : ι → Fin G'.n ⊕ ι → LF p Kb := fun l =>
    rowRel l - ∑ k ∈ Finset.univ.erase k₀, (fun j => (rowLF p w G' (A' l) k * (Q' k)⁻¹) *
      lineRel k j) with hnewRel
  have hnew : ∀ l, Indep.Rel Fq p U M X (newRel l) := fun l =>
    Indep.rel_sub p U M hU X _ _ (hrowR l) (rel_sum p U M hU X _ _ fun k hk =>
      Indep.rel_smul p U M hU X hXh _ _ (hline k (Finset.ne_of_mem_erase hk)))
  have hnew_inr : ∀ l l', newRel l (Sum.inr l') = if l' = l then -1 else 0 := by
    intro l l'
    simp [hnewRel, hrowRel, hlineRel, Finset.sum_apply]
  have hnew_inl : ∀ l k, k ≠ k₀ → newRel l (Sum.inl k) = 0 := by
    intro l k hk
    simp only [hnewRel, hrowRel, hlineRel, Pi.sub_apply, Finset.sum_apply, Sum.elim_inl]
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩)]
    · rw [if_neg hk, if_pos rfl, mul_assoc, inv_mul_cancel₀ (hQ'0 k hk), mul_one, sub_self]
    · intro k'' _ hk''
      rw [if_neg hk, if_neg (Ne.symm hk''), mul_zero]
  -- two distinct rows
  obtain ⟨l₁, l₂, h12⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
  set R : ι → LF p Kb := fun l => newRel l (Sum.inl k₀) with hR
  obtain ⟨F, hF, hF0, l', hl'⟩ : ∃ F : Fin G'.n ⊕ ι → LF p Kb, Indep.Rel Fq p U M X F ∧
      (∀ k, F (Sum.inl k) = 0) ∧ ∃ l', F (Sum.inr l') ≠ 0 := by
    by_cases hR1 : R l₁ = 0
    · refine ⟨newRel l₁, hnew l₁, fun k => ?_, l₁, ?_⟩
      · by_cases hk : k = k₀
        · subst hk; exact hR1
        · exact hnew_inl l₁ k hk
      · rw [hnew_inr, if_pos rfl]; exact neg_ne_zero.2 one_ne_zero
    · refine ⟨(fun j => (R l₂ * (R l₁)⁻¹) * newRel l₁ j) - newRel l₂,
        Indep.rel_sub p U M hU X _ _ (Indep.rel_smul p U M hU X hXh _ _ (hnew l₁)) (hnew l₂),
        fun k => ?_, l₂, ?_⟩
      · by_cases hk : k = k₀
        · subst hk
          show R l₂ * (R l₁)⁻¹ * R l₁ - R l₂ = 0
          rw [mul_assoc, inv_mul_cancel₀ hR1, mul_one, sub_self]
        · simp only [Pi.sub_apply]
          rw [hnew_inl l₁ k hk, hnew_inl l₂ k hk, mul_zero, sub_zero]
      · simp only [Pi.sub_apply]
        rw [hnew_inr, hnew_inr, if_neg (Ne.symm h12), if_pos rfl, mul_zero, zero_sub, neg_neg]
        exact one_ne_zero
  -- drop the `z`-coordinates
  have hZ : IsZeroInCompl (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U
      (fun l => Indep.dgL p U (F (Sum.inr l))) (fun l => uSeq U (xs l)) := by
    unfold Indep.Rel IsZeroInCompl at hF
    unfold IsZeroInCompl
    refine hF.congr fun T => ?_
    congr 1
    rw [Fintype.sum_sum_type]
    simp [hF0, truncApply, hX]
  have h0 := congrFun (hD _ (fun l => isInDL_dgL p U _) hZ) l'
  exact hl' (dgL_injective p U (by rw [h0, map_zero]; rfl))

end Main

end

end ZilberPinkCurves.QuotLine
