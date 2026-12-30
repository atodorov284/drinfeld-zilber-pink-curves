module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkCurves.Infra.Stmts
public import DrinfeldZilberPinkCurves.Infra.BdFinSep
public import DrinfeldZilberPinkCurves.Infra.BdFinLarge
public import DrinfeldZilberPinkCurves.Infra.BdFinSmall
public import DrinfeldZilberPinkCurves.Proofs.BdFinEndgame
public import DrinfeldZilberPinkCurves.Infra.BdFinPsi
public import DrinfeldZilberPinkLowDim.Infra.Sec7PeriodData
public import DrinfeldZilberPinkLowDim.Proofs.GaloisBase
public import DrinfeldZilberPinkLowDim.Proofs.ZL16
public import DrinfeldZilberPinkLowDim.Proofs.Sec5PosN1
public import DrinfeldZilberPinkLowDim.Proofs.ZL6

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# `thm:bdfin`: bounded degree gives finiteness

Leaf F-BDFIN of `goals/zp-curves` (worker `kepler-bdfin`). Manuscript Theorem 8.5
(the manuscript, l. 468-482).

## Split (statement first)

The proof is an induction on `dim G' = G.n`. For a fixed `G` with the induction hypothesis
`BdfinBelow G.n` (the theorem for all products of smaller dimension) and an infinite set of
optimal points of degree `≤ D₀` we choose an injective sequence `x_n` of such points. Then:

* `bdfin_sep_field`: replace `K` by `K^{p^{-e}}` with `p^e ≥ D₀`, a good field over which the
  extensions `K(x_n)/K` become separable, without increasing the degrees (paper, first sentence).
* Either some nonzero special subgroup `H = H_R` lies in the group `H_{x_n}` of `⟨x_n⟩` for
  infinitely many `n`; then `bdfin_large` (the paper's "A large generator", from the point where
  the special subgroup `H` is found) contradicts the induction hypothesis.
* Or every nonzero special subgroup lies in `H_{x_n}` for finitely many `n` only; then
  `bdfin_small` derives a contradiction. Its proof is the rest of the paper's proof: reduced bases
  (`ReducedCorStmt`), the dichotomy large/small generator (a large generator produces a fixed
  nonzero `H` with `H ⊆ H_{x_n}` for `𝒰`-most `n`, excluded here), and the case "all generators
  small" through `MovingStmt`, Łoś and [LD, Lemmas 3.1(b), 4.4].

Deviation (MANUSCRIPT_ISSUES): the case distinction is made on the intrinsic property "a fixed
nonzero special subgroup lies in `H_{x_n}` for infinitely many `n`" instead of the asymptotics of
the reduced generators; the large-generator argument then only needs the subgroup `H`.
-/

universe v w

namespace ZilberPinkCurves.BdFin

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  Filter
open scoped Topology

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- `H_R ⊆ H_x`: the special subgroup `H_R` lies in the group of every special subvariety
containing `x` (equivalently, in the group of `⟨x⟩`). -/
def SubGroupOf (G : ProdModule Fq Kb) (R : G.RelSys) (x : Fin G.n → Kb) : Prop :=
  ∀ (t : Fin G.n → Kb) (R' : G.RelSys), IsTorsion G Kb t → x ∈ transl t (R'.specialSet Kb) →
    R.specialSet Kb ⊆ R'.specialSet Kb

variable (Fq Kb) in
/-- The conclusion of `thm:bdfin` for one product `G`, with its `G`-dependent hypotheses. -/
def BdfinFor (G : ProdModule Fq Kb) : Prop :=
  (G.cd.ℓ ≤ 1 ∨ H_ZywinaNorm Fq Kb) → IsNormalized G → HasMaxOrders G →
    ∀ (K : IntermediateField (RatFunc Fq) Kb), IsGoodField G K →
    ∀ (Cv : Set (Fin G.n → Kb)), IsIrred Cv → varDim Cv = 1 → IsDefinedOver K Cv →
    ∀ D₀ : ℕ, {x | x ∈ optimalPoints G Kb Cv ∧ fullDeg K x ≤ D₀}.Finite

variable (Fq Kb) in
/-- The induction hypothesis: `thm:bdfin` for all products of dimension `< n`. -/
def BdfinBelow (n : ℕ) : Prop := ∀ G' : ProdModule Fq Kb, G'.n < n → BdfinFor Fq Kb G'

/-- **Reduction to separable extensions** (paper l. 474: "Replacing `K` by `K^{p^{-e}}` with
`p^e ≥ D_0` … we may assume that all extensions `K(x)/K` in question are separable"). Route:
`K' = {c ∈ k̄ : c^{p^e} ∈ K}` is an intermediate field (Frobenius is injective), finite over `k`
(`[K' : k^{p^{-e}}] = [K : k]` via Frobenius, `[k^{p^{-e}} : k] = p^e`), contains `K`; for `x` with
`[K(x) : K] ≤ D₀` the inseparable exponent of each coordinate is `≤ D₀ ≤ p^e`, so `c^{p^e}` is
separable over `K`, hence `c` is separable over `K'`; and `[K'(x) : K'] ≤ [K(x) : K]`. -/
theorem bdfin_sep_field (G : ProdModule Fq Kb) (K : IntermediateField (RatFunc Fq) Kb)
    (hK : IsGoodField G K) (D₀ : ℕ) :
    ∃ K' : IntermediateField (RatFunc Fq) Kb, K ≤ K' ∧ IsGoodField G K' ∧
      ∀ x : Fin G.n → Kb, fullDeg K x ≤ D₀ →
        fullDeg K' x ≤ D₀ ∧ Algebra.IsSeparable K' (IntermediateField.adjoin K' (Set.range x)) := by
  classical
  let p := ringChar Fq
  haveI : CharP Fq p := ringChar.charP Fq
  haveI hpF : Fact p.Prime := ⟨CharP.char_is_prime Fq p⟩
  have hinj : Function.Injective ((algebraMap (RatFunc Fq) Kb).comp
      (algebraMap Fq (RatFunc Fq))) := by
    rw [RingHom.coe_comp]
    exact (algebraMap (RatFunc Fq) Kb).injective.comp (algebraMap Fq (RatFunc Fq)).injective
  haveI : CharP Kb p := charP_of_injective_ringHom hinj p
  haveI := hK.1
  refine ⟨BdFinSep.frobPre p D₀ K, BdFinSep.le_frobPre p D₀ K,
    ⟨BdFinSep.frobPre_finiteDimensional p D₀ K, fun lam j => BdFinSep.le_frobPre p D₀ K (hK.2.1 lam j),
      fun lam b hb j => BdFinSep.le_frobPre p D₀ K (hK.2.2 lam b hb j)⟩, fun x hx => ?_⟩
  have hD : D₀ ≤ p ^ D₀ := (Nat.lt_pow_self hpF.out.one_lt).le
  exact ⟨le_trans (BdFinSep.fullDeg_mono (BdFinSep.le_frobPre p D₀ K) x) hx,
    BdFinSep.isSeparable_adjoin_frobPre p D₀ K x (le_trans hx hD)⟩

/-- The fibres on `Cv` of the quotient map by `H_R` are finite, given one optimal point `x₀` with
`H_R ⊆ H_{x₀}` (otherwise `Cv ⊆ x₀ + H_R ⊆ ⟨x₀⟩`, against optimality). -/
theorem fibres_finite (G : ProdModule Fq Kb) (R : G.RelSys) {Cv : Set (Fin G.n → Kb)}
    (hC : IsIrred Cv) (hd : varDim Cv = 1) {m : ℕ} (f : Fin m → MvPolynomial (Fin G.n) Kb)
    (hadd : ∀ x y, polyMap f Kb (x + y) = polyMap f Kb x + polyMap f Kb y)
    (hsub' : ∀ x y, polyMap f Kb (x - y) = polyMap f Kb x - polyMap f Kb y)
    (T : Set (Fin G.n → Kb)) (hTfin : T.Finite)
    (hker : {x | polyMap f Kb x = 0} = ⋃ t ∈ T, transl t (R.specialSet Kb))
    (x₀ : Fin G.n → Kb) (hx₀ : x₀ ∈ optimalPoints G Kb Cv) (hx₀R : SubGroupOf G R x₀)
    (hineq : specialDim G Kb {x₀} + 1 < specialDim G Kb Cv) (z : Fin m → Kb) :
    (Cv ∩ polyMap f Kb ⁻¹' {z}).Finite := by
  classical
  by_contra hinf
  have hHR := (WeakZilberPink.special_isConnAlgSubgroup_proof G (C := Kb) R).1.1
  have hcl : IsZarClosed (Cv ∩ polyMap f Kb ⁻¹' {z}) :=
    ZilberPink.Infra.isZarClosed_inter hC.1 (Proofs.Projection.isZarClosed_preimage f
      (WeakZilberPink.Anomalous.isIrred_singleton z).1)
  have heq : Cv ∩ polyMap f Kb ⁻¹' {z} = Cv := by
    by_contra hne
    exact hinf (BdFinLarge.finite_of_closed_of_ssubset_curve hC hd hcl
      Set.inter_subset_left hne)
  have hmem : ∀ y ∈ Cv, polyMap f Kb y = z := by
    intro y hy
    have : y ∈ Cv ∩ polyMap f Kb ⁻¹' {z} := by rw [heq]; exact hy
    exact this.2
  have hx₀C : x₀ ∈ Cv := hx₀.2.1 rfl
  have hcover : Cv ⊆ ⋃ t ∈ hTfin.toFinset, transl (x₀ + t) (R.specialSet Kb) := by
    intro y hy
    have hy' : polyMap f Kb (y - x₀) = 0 := by
      rw [hsub', hmem y hy, hmem x₀ hx₀C, sub_self]
    have : y - x₀ ∈ {x | polyMap f Kb x = 0} := hy'
    rw [hker] at this
    obtain ⟨t, ht, h, hh, hth⟩ := Set.mem_iUnion₂.1 this
    refine Set.mem_iUnion₂.2 ⟨t, hTfin.mem_toFinset.2 ht, h, hh, ?_⟩
    have hth' : t + h = y - x₀ := hth
    show x₀ + t + h = y
    rw [add_assoc, hth']; abel
  obtain ⟨t, -, hCt⟩ := Proofs.Projection.irred_subset_of_subset_biUnion' hC hTfin.toFinset _
    (fun t _ => ZilberPink.Infra.isZarClosed_transl _ ⟨R.specialIdeal Kb, rfl⟩) hcover
  obtain ⟨h₀, hh₀, hx₀eq⟩ := hCt hx₀C
  have hx₀eq' : x₀ + t + h₀ = x₀ := hx₀eq
  have hth : t + h₀ = 0 := by
    have : x₀ + (t + h₀) = x₀ + 0 := by rw [add_zero, ← add_assoc]; exact hx₀eq'
    exact add_left_cancel this
  obtain ⟨t', R', ht', hR'd, hx₀R'⟩ := OptimalProofs.specialDim_spec G {x₀}
  have hx₀t' : x₀ ∈ transl t' (R'.specialSet Kb) := hx₀R' rfl
  have hRR' := hx₀R t' R' ht' hx₀t'
  have hHR' := (WeakZilberPink.special_isConnAlgSubgroup_proof G (C := Kb) R').1.1
  obtain ⟨h₁, hh₁, hx₀'⟩ := hx₀t'
  have hx₀'' : t' + h₁ = x₀ := hx₀'
  have hCR' : Cv ⊆ transl t' (R'.specialSet Kb) := by
    intro y hy
    obtain ⟨h, hh, hyeq⟩ := hCt hy
    have hyeq' : x₀ + t + h = y := hyeq
    have htH : t + h ∈ R.specialSet Kb := by
      have h2 : t + h = h + -h₀ := by
        have : t = -h₀ := eq_neg_of_add_eq_zero_left hth
        rw [this]; abel
      rw [h2]
      exact hHR.add_mem _ hh _ (hHR.neg_mem _ hh₀)
    refine ⟨h₁ + (t + h), hHR'.add_mem _ hh₁ _ (hRR' htH), ?_⟩
    show t' + (h₁ + (t + h)) = y
    rw [← hyeq', ← add_assoc, hx₀'', add_assoc]
  have h1 := OptimalProofs.specialDim_le G ht' hCR'
  omega

/-- **A large generator** (paper l. 480, from "Let `H ≠ 0` be the special subgroup …" on). If
`H = H_R ≠ 0`, only finitely many optimal points `x` of degree `≤ D₀` have `H ⊆ H_x`. Route: the
special quotient `f : G → G_H` with `(ker f)^0 = H` (`Projection.quotient_map`, followed by
`lem:maximal` to get maximal orders, over a good field containing `K`), `C_1 = closure f(C)` is a
curve since `x` is isolated in `C ∩ (x + H)` ([LD, Lemma 4.2]), `f(x)` is optimal in `C_1` by
[LD, Lemma 3.1(d)] (the defect computation of the paper), `[K'(f(x)) : K'] ≤ D₀`, the induction
hypothesis for `G_H` (`dim G_H = n - dim H < n`) and the finite fibres of `f|_C`. -/
theorem bdfin_large (G : ProdModule Fq Kb) (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq)
    (hZO : H_ZywinaOpen Fq Kb) (hZS : H_ZywinaStruct Fq Kb)
    (hZN : G.cd.ℓ ≤ 1 ∨ H_ZywinaNorm Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (IH : BdfinBelow Fq Kb G.n)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (Cv : Set (Fin G.n → Kb)) (hC : IsIrred Cv) (hd : varDim Cv = 1) (hCK : IsDefinedOver K Cv)
    (D₀ : ℕ) (R : G.RelSys) (hR : 0 < R.dim) :
    {x | x ∈ optimalPoints G Kb Cv ∧ fullDeg K x ≤ D₀ ∧ SubGroupOf G R x}.Finite := by
  classical
  obtain ⟨GJ, f, hGJ, hdim, hlin, hsurj, ⟨T, hTfin, hker⟩, hd1, hd2, hmaxJ, hℓ, hψ⟩ :=
    BdFinQuot.quotient_map_cls G hG R
  set S := {x | x ∈ optimalPoints G Kb Cv ∧ fullDeg K x ≤ D₀ ∧ SubGroupOf G R x} with hSdef
  rcases S.eq_empty_or_nonempty with hS | ⟨x₀, hx₀⟩
  · rw [hS]; exact Set.finite_empty
  have hadd : ∀ x y, polyMap f Kb (x + y) = polyMap f Kb x + polyMap f Kb y := hlin.1
  have hsub' : ∀ x y, polyMap f Kb (x - y) = polyMap f Kb x - polyMap f Kb y := by
    intro x y
    have := hadd (x - y) y
    rw [sub_add_cancel] at this
    rw [this, add_sub_cancel_right]
  have hCne : ∀ x, Cv ≠ {x} := by
    intro x h
    rw [h, OptimalProofs.varDim_singleton] at hd
    exact zero_ne_one hd
  have hmemC : ∀ x ∈ optimalPoints G Kb Cv, x ∈ Cv := fun x hx => hx.2.1 rfl
  have hoptineq : ∀ x ∈ optimalPoints G Kb Cv, specialDim G Kb {x} + 1 < specialDim G Kb Cv := by
    intro x hx
    have h := hx.2.2 Cv hC (Set.singleton_subset_iff.2 (hmemC x hx)) le_rfl (hCne x)
    rw [hd, OptimalProofs.varDim_singleton, add_zero] at h
    exact_mod_cast h
  have hHR := (WeakZilberPink.special_isConnAlgSubgroup_proof G (C := Kb) R).1.1
  -- the fibres of `f` on `Cv` are finite
  have hfib : ∀ z, (Cv ∩ polyMap f Kb ⁻¹' {z}).Finite :=
    fibres_finite G R hC hd f hadd hsub' T hTfin hker x₀ hx₀.1 hx₀.2.2 (hoptineq x₀ hx₀.1)
  -- the image curve
  set C1 := zarCl (polyMap f Kb '' Cv) with hC1def
  have hC1 : IsIrred C1 := Proofs.Projection.isIrred_closure_image f hC
  have hsubC1 : polyMap f Kb '' Cv ⊆ C1 := MvPolynomial.zeroLocus_vanishingIdeal_le _
  have hC1d : varDim C1 = 1 := by
    refine le_antisymm (hd ▸ BdFinLarge.varDim_closure_image_le f hC) ?_
    by_contra hlt
    obtain ⟨z, hz⟩ := Proofs.Projection.eq_singleton_of_varDim_lt_one hC1 hlt
    have hCfin : Cv.Finite := (hfib z).subset fun y hy => ⟨hy, hz ▸ hsubC1 ⟨y, hy, rfl⟩⟩
    obtain ⟨p, -, hp⟩ := Proofs.Projection.irred_subset_of_subset_biUnion' hC hCfin.toFinset
      (fun p => ({p} : Set (Fin G.n → Kb)))
      (fun p _ => (WeakZilberPink.Anomalous.isIrred_singleton p).1)
      (fun y hy => Set.mem_iUnion₂.2 ⟨y, hCfin.mem_toFinset.2 hy, rfl⟩)
    obtain ⟨y, hy⟩ := WeakZilberPink.Optimal.irred_nonempty hC
    have : Cv = {p} := Set.Subset.antisymm hp (by
      rintro _ rfl; have := hp hy; rw [Set.mem_singleton_iff] at this; exact this ▸ hy)
    exact hCne p this
  -- a good field for `G_J` over which `f` and `C_1` are defined
  obtain ⟨K₁, hKK₁, hK₁, hfK₁⟩ := BdFinLarge.exists_goodField_coeffs G K hK (Finset.univ.image f)
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian
    (MvPolynomial.vanishingIdeal Kb (polyMap f Kb '' Cv)) : Ideal.FG _)
  obtain ⟨K₂, hK₁K₂, hK₂, hsK₂⟩ := BdFinLarge.exists_goodField_coeffs G K₁ hK₁ s
  have hC1K₂ : IsDefinedOver K₂ C1 :=
    ⟨↑s, fun p hp m => hsK₂ p hp m, by rw [hC1def]; unfold zarCl; rw [← hs]⟩
  have hK₂J : IsGoodField GJ K₂ := by
    refine ⟨hK₂.1, fun l j => ?_, fun l b hb j => ?_⟩
    · obtain ⟨lam, h⟩ := hψ l
      rw [h]; exact hK₂.2.1 lam j
    · obtain ⟨lam, h⟩ := hψ l
      rw [h] at hb; exact hK₂.2.2 lam b hb j
  have hfK₂ : ∀ i m, (f i).coeff m ∈ K₂ := fun i m =>
    hK₁K₂ (hfK₁ (f i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)) m)
  -- the induction hypothesis
  have hfin := IH GJ (by omega) (hZN.imp (fun h => le_trans hℓ h) id) hGJ (hmaxJ hmax) K₂ hK₂J C1
    hC1 hC1d hC1K₂ D₀
  -- `f` maps `S` into the finite set
  have hmap : ∀ x ∈ S, polyMap f Kb x ∈
      {z | z ∈ optimalPoints GJ Kb C1 ∧ fullDeg K₂ z ≤ D₀} := by
    intro x hx
    refine ⟨⟨WeakZilberPink.Anomalous.isIrred_singleton _,
      Set.singleton_subset_iff.2 (hsubC1 ⟨x, hmemC x hx.1, rfl⟩), ?_⟩, ?_⟩
    · intro W' hW' hxW' hW'C1 hne
      have h1 : (1 : WithBot ℕ∞) ≤ varDim W' := by
        by_contra hlt
        obtain ⟨y, hy⟩ := Proofs.Projection.eq_singleton_of_varDim_lt_one hW' hlt
        apply hne
        rw [hy]
        have := hxW' rfl
        rw [hy, Set.mem_singleton_iff] at this
        rw [this]
      have hW'eq : W' = C1 := by
        by_contra hne'
        have hlt := Infra.varDim_lt_of_ssubset hW' hC1 (ssubset_of_subset_of_ne hW'C1 hne')
        rw [hC1d] at hlt
        exact absurd (lt_of_le_of_lt h1 hlt) (lt_irrefl _)
      subst hW'eq
      rw [hC1d, OptimalProofs.varDim_singleton, add_zero]
      -- `dim ⟨f x⟩ + dim H ≤ dim ⟨x⟩`
      obtain ⟨t, R', ht, hR'd, hxR'⟩ := OptimalProofs.specialDim_spec G {x}
      obtain ⟨t₁, R₁, ht₁, hR₁, himg⟩ := BdFinLarge.image_special hP hT hG hGJ f hlin hsurj R hd1
        t R' ht (hx.2.2 t R' ht (hxR' rfl))
      have hA := OptimalProofs.specialDim_le GJ ht₁
        (Set.singleton_subset_iff.2 (himg ⟨x, hxR' rfl, rfl⟩))
      -- `dim ⟨Cv⟩ ≤ dim ⟨C_1⟩ + dim H`
      obtain ⟨u₁, Q₁, hu₁, hQ₁d, hC1Q₁⟩ := OptimalProofs.specialDim_spec GJ C1
      obtain ⟨u, Q, hu, hQ, hCvQ⟩ := BdFinLarge.preimage_special hP hT hG hGJ f hlin hsurj R hd2
        u₁ Q₁ hu₁ Cv hC (fun y hy => hC1Q₁ (hsubC1 ⟨y, hy, rfl⟩))
      have hB := OptimalProofs.specialDim_le G hu hCvQ
      have hineq := hoptineq x hx.1
      have : specialDim GJ Kb {polyMap f Kb x} + 1 < specialDim GJ Kb C1 := by omega
      exact_mod_cast this
    · -- the degree
      have hint : ∀ y : Kb, IsIntegral K₂ y := fun y =>
        ((Algebra.IsAlgebraic.isAlgebraic (R := RatFunc Fq) y).tower_top K₂).isIntegral
      have : Finite (Set.range x) := Set.finite_range x |>.to_subtype
      have : FiniteDimensional K₂ (IntermediateField.adjoin K₂ (Set.range x)) :=
        IntermediateField.finiteDimensional_adjoin fun y _ => hint y
      have hle : IntermediateField.adjoin K₂ (Set.range (polyMap f Kb x)) ≤
          IntermediateField.adjoin K₂ (Set.range x) := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        have := BdFinLarge.eval_mem_adjoin K₂ x (f i) (hfK₂ i)
        simpa [ZilberPinkLowDim.polyMap, MvPolynomial.coe_aeval_eq_eval] using this
      calc fullDeg K₂ (polyMap f Kb x) ≤ fullDeg K₂ x :=
            IntermediateField.finrank_le_of_le_right hle
        _ ≤ fullDeg K x := BdFinSep.fullDeg_mono (hKK₁.trans hK₁K₂) x
        _ ≤ D₀ := hx.2.1
  -- conclusion
  refine (hfin.biUnion fun z _ => hfib z).subset ?_
  intro x hx
  exact Set.mem_biUnion (hmap x hx) ⟨hmemC x hx.1, rfl⟩

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- `evalAdd` of a coefficient sequence in `L` at a point of `L` lies in `L`. -/
theorem evalAdd_mem {F : Type*} [Field F] [Algebra F Kb] {L : IntermediateField F Kb} (b : ℕ → Kb) (hb : ∀ j, b j ∈ L)
    {z : Kb} (hz : z ∈ L) : evalAdd (Fintype.card Fq) b z ∈ L := by
  unfold evalAdd
  refine finsum_induction (p := fun y => y ∈ L) (zero_mem _) (fun _ _ => add_mem) fun j => ?_
  exact mul_mem (by simpa using hb j) (pow_mem hz _)

/-- A torsion point has canonical height `0`, so `ĥ(z - τ) ≤ ĥ(z)`. -/
theorem canHeight_sub_torsion_le (ψ : DrinfeldData Fq Kb) (z τ : Kb)
    (hτ : IsTorsionPt (C := Kb) ψ τ) :
    ZilberPink.Infra.FFHeight.canHeight ψ (z - τ) ≤ ZilberPink.Infra.FFHeight.canHeight ψ z := by
  obtain ⟨a, ha, haτ⟩ := hτ
  have h0 : ZilberPink.Infra.FFHeight.canHeight ψ τ = 0 := by
    have h := ZilberPink.Infra.FFHeight.canHeight_phi ψ ha τ
    have h' : ZilberPink.Infra.FFHeight.phiEval ψ a τ = 0 := haτ
    rw [h', ZilberPink.Infra.FFHeight.canHeight_zero] at h
    have hpos : (0 : ℝ) < (Fintype.card Fq : ℝ) ^ (ψ.r * a.natDegree) :=
      pow_pos (by exact_mod_cast Fintype.card_pos) _
    nlinarith [ZilberPink.Infra.FFHeight.canHeight_nonneg ψ τ]
  have := ZilberPink.Infra.FFHeight.canHeight_sub_le ψ z τ
  linarith

open Classical in
/-- **Reduced bases for every point** (`cor:reduced` applied to the block-`λ` coordinates of each
`x_n`, with `m = n_λ`). -/
theorem reduced_seq (hred : ReducedCorStmt Fq Kb) (G : ProdModule Fq Kb) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (x : ℕ → Fin G.n → Kb) :
    ∃ (a₀ : Fin G.cd.ℓ → Polynomial Fq) (C' : Fin G.cd.ℓ → ℝ), (∀ lam, a₀ lam ≠ 0) ∧
      ∀ lam n, ∃ (t : ℕ) (w : Fin t → Kb),
        (∀ l, w l ∈ IntermediateField.adjoin K (Set.range (x n))) ∧
        (∀ i : G.Idx lam, ∃ b : Fin t → Kb, (∀ l, b l ∈ endDiffs (G.cd.ψ lam)) ∧
          IsTorsionPt (C := Kb) (G.cd.ψ lam)
            (psiAct (G.cd.ψ lam) (a₀ lam) (x n i.1) - ∑ l, psiEnd G lam (b l) (w l)) ∧
          ∀ l, absE (G.E lam) (b l) ^ (G.cd.ψ lam).r * hhatBlock G lam (w l) ≤
            C' lam * hhat G (x n)) ∧
        (∀ b : Fin t → Kb, (∀ l, b l ∈ endDiffs (G.cd.ψ lam)) →
          IsTorsionPt (C := Kb) (G.cd.ψ lam) (∑ l, psiEnd G lam (b l) (w l)) → b = 0) ∧
        (∀ l, w l ∈ bSpan G lam (Finset.univ.image fun i : G.Idx lam => x n i.1)) := by
  classical
  choose C₀ a₀ ha₀ hS using fun lam => hred G hG hmax lam (Fintype.card (G.Idx lam))
  refine ⟨a₀, fun lam => max (C₀ lam) 0 *
    (Fintype.card Fq : ℝ) ^ ((G.cd.ψ lam).r * (a₀ lam).natDegree), ha₀, fun lam n => ?_⟩
  set S : Finset Kb := Finset.univ.image fun i : G.Idx lam => x n i.1
  obtain ⟨t, w, hwS, hind, hrep, hbd⟩ := hS lam S (Finset.card_image_le.trans (by simp))
  have hcoef : ∀ c ∈ endDiffs (G.cd.ψ lam), ∀ j, ZilberPinkLowDim.Sec5.endoOf G lam c j ∈ K := fun c hc j =>
    hK.2.2 lam _ (Sec5PolarProof.endoOf_spec G lam hc).1 j
  refine ⟨t, w, fun l => ?_, fun i => ?_, hind, hwS⟩
  · obtain ⟨c, hc, hz⟩ := hwS l
    rw [hz]
    refine sum_mem fun s _ => ?_
    have hs : (s : Kb) ∈ IntermediateField.adjoin K (Set.range (x n)) := by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 s.2
      rw [← hi]; exact IntermediateField.subset_adjoin _ _ ⟨i.1, rfl⟩
    exact evalAdd_mem _ (fun j =>
      (IntermediateField.adjoin K (Set.range (x n))).algebraMap_mem ⟨_, hcoef _ (hc s) j⟩) hs
  · have hxS : x n i.1 ∈ bSpan G lam S := by
      refine ⟨fun s => if (s : Kb) = x n i.1 then 1 else 0, fun s => ?_, ?_⟩
      · dsimp only
        split_ifs
        · exact PointClosureProof.one_mem_endDiffs lam
        · exact Sec5PosN1.zero_mem_endDiffs' G lam
      · have hmem : x n i.1 ∈ S := Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
        rw [Finset.sum_eq_single (⟨x n i.1, hmem⟩ : S)]
        · simp [psiEnd, Sec5PosN1.endoOf_one, ZL6.evalAdd_addIdG]
        · intro s _ hs
          have : (s : Kb) ≠ x n i.1 := fun h => hs (Subtype.ext h)
          simp [this, psiEnd, Sec5PosN1.endoOf_zero, evalAdd]
        · simp
    obtain ⟨b, hb, htor⟩ := hrep _ hxS
    refine ⟨b, hb, htor, fun l => ?_⟩
    have h1 := (le_ciSup (Finite.bddAbove_range _) l).trans (hbd b hb)
    have h2 : hhatBlock G lam (∑ l, psiEnd G lam (b l) (w l)) ≤
        (Fintype.card Fq : ℝ) ^ ((G.cd.ψ lam).r * (a₀ lam).natDegree) * hhat G (x n) := by
      have heq : ∑ l, psiEnd G lam (b l) (w l) = psiAct (G.cd.ψ lam) (a₀ lam) (x n i.1) -
          (psiAct (G.cd.ψ lam) (a₀ lam) (x n i.1) - ∑ l, psiEnd G lam (b l) (w l)) := by ring
      rw [heq]
      refine (canHeight_sub_torsion_le _ _ _ htor).trans ?_
      rw [show psiAct (G.cd.ψ lam) (a₀ lam) (x n i.1) =
        ZilberPink.Infra.FFHeight.phiEval (G.cd.ψ lam) (a₀ lam) (x n i.1) from rfl,
        ZilberPink.Infra.FFHeight.canHeight_phi _ (ha₀ lam)]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by positivity) _)
      have hφ : G.φ i.1 = G.cd.ψ lam := by rw [hG.2 i.1, i.2]
      have := Finset.single_le_sum (f := fun j => ZilberPink.Infra.FFHeight.canHeight (G.φ j) (x n j))
        (fun j _ => ZilberPink.Infra.FFHeight.canHeight_nonneg _ _) (Finset.mem_univ i.1)
      have hdef : hhat G (x n) = ∑ j, ZilberPink.Infra.FFHeight.canHeight (G.φ j) (x n j) := rfl
      rw [hdef]
      simpa [hφ] using this
    have hpow : (0 : ℝ) ≤ (Fintype.card Fq : ℝ) ^ ((G.cd.ψ lam).r * (a₀ lam).natDegree) :=
      pow_nonneg (by positivity) _
    have hh : 0 ≤ hhat G (x n) := ZilberPink.Infra.FFHeight.canHeightProd_nonneg _ _
    calc absE (G.E lam) (b l) ^ (G.cd.ψ lam).r * hhatBlock G lam (w l)
        ≤ C₀ lam * hhatBlock G lam (∑ l, psiEnd G lam (b l) (w l)) := h1
      _ ≤ max (C₀ lam) 0 * hhatBlock G lam (∑ l, psiEnd G lam (b l) (w l)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _)
            (ZilberPink.Infra.FFHeight.canHeight_nonneg _ _)
      _ ≤ max (C₀ lam) 0 * ((Fintype.card Fq : ℝ) ^ ((G.cd.ψ lam).r * (a₀ lam).natDegree) *
            hhat G (x n)) := mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
      _ = _ := by ring

/-- The relation system of the special subgroup `H` whose Lie algebra is spanned by the column
`(β_j col_j)_j` of block `λ`: all rows outside `λ`, and in block `λ` the rows `c` with
`∑_j c_j β_j col_j = 0`. -/
def colRel (G : ProdModule Fq Kb) (lam : Fin G.cd.ℓ) (col : Fin G.n → Kb) : G.RelSys :=
  ⟨fun μ =>
    { carrier := {c | μ = lam → ∑ i : G.Idx μ, (c i : Kb) * G.β i.1 * col i.1 = 0}
      add_mem' := fun {c c'} hc hc' h => by
        simp only [Pi.add_apply, IntermediateField.coe_add, add_mul, Finset.sum_add_distrib,
          hc h, hc' h, add_zero]
      zero_mem' := fun _ => by simp
      smul_mem' := fun e c hc h => by
        simp only [Pi.smul_apply, smul_eq_mul, IntermediateField.coe_mul, mul_assoc]
        rw [← Finset.mul_sum]
        simp only [← mul_assoc]
        rw [hc h, mul_zero] }⟩

/-- `H_{colRel}` has positive dimension when the column is nonzero and supported in block `λ`. -/
theorem colRel_dim_pos (G : ProdModule Fq Kb) (lam : Fin G.cd.ℓ) (col : Fin G.n → Kb)
    (hsupp : ∀ j, G.cd.cls j ≠ lam → col j = 0) (hne : ∃ j, col j ≠ 0) :
    0 < (colRel G lam col).dim := by
  classical
  obtain ⟨j₀, hj₀⟩ := hne
  let v : Fin G.n → Kb := fun j => G.β j * col j
  have hv : v ∈ (colRel G lam col).subspace Kb := by
    simp only [RelSys.subspace, Submodule.mem_iInf, LinearMap.mem_ker]
    intro μ c hc
    simp only [ProdModule.form, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul, v]
    by_cases hμ : μ = lam
    · have := hc hμ
      simpa [mul_assoc] using this
    · refine Finset.sum_eq_zero fun i _ => ?_
      rw [hsupp i.1 (i.2.trans_ne hμ), mul_zero, mul_zero]
  have hv0 : v ≠ 0 := fun h => by
    have := congrFun h j₀
    simp only [v, Pi.zero_apply, mul_eq_zero] at this
    rcases this with h | h
    · exact ZL6.beta_ne_zero G j₀ h
    · exact hj₀ h
  unfold RelSys.dim
  exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨v, hv⟩, fun h => hv0 (congrArg Subtype.val h)⟩

/-- **A constant column gives `H ⊆ H_x`** ("A relation row of `x_n` kills every column",
[LD, Lemma 3.1(e)]). If `ψ_a(x_i) ≡ ∑_l ψ_{b_{i,l}}(w_l)` modulo torsion with the `w_l` independent
modulo torsion, then `H_{colRel(b_{·,l₀})} ⊆ H_x`. -/
theorem large_gives_H (G : ProdModule Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (lam : Fin G.cd.ℓ) (a : Polynomial Fq) {t : ℕ} (w : Fin t → Kb) (x : Fin G.n → Kb)
    (b : G.Idx lam → Fin t → Kb) (hb : ∀ i l, b i l ∈ endDiffs (G.cd.ψ lam))
    (hrep : ∀ i, IsTorsionPt (C := Kb) (G.cd.ψ lam)
      (psiAct (G.cd.ψ lam) a (x i.1) - ∑ l, psiEnd G lam (b i l) (w l)))
    (hind : ∀ b : Fin t → Kb, (∀ l, b l ∈ endDiffs (G.cd.ψ lam)) →
      IsTorsionPt (C := Kb) (G.cd.ψ lam) (∑ l, psiEnd G lam (b l) (w l)) → b = 0)
    (l₀ : Fin t) :
    SubGroupOf G (colRel G lam fun j => if h : G.cd.cls j = lam then b ⟨j, h⟩ l₀ else 0) x := by
  classical
  intro t' R' ht' hx
  refine ZL1.specialSet_anti (fun μ c hc => ?_)
  intro hμ
  subst hμ
  obtain ⟨a', ha', hca'⟩ := BdFinPsi.exists_clear_fin G μ hmax c
  have hβ : ∀ i : G.Idx μ, G.β i.1 ∈ endDiffs (G.cd.ψ μ) := fun i => by
    have := ParamConstr.beta_mem_endDiffs G hG i.1
    rwa [i.2] at this
  let d : G.Idx μ → Kb := fun i => polyToK a' * (c i : Kb) * G.β i.1
  have hd : ∀ i, d i ∈ endDiffs (G.cd.ψ μ) := fun i => BdFinPsi.mul_mem G μ (hca' i) (hβ i)
  let brow : G.Idx μ → ℕ → Kb := fun i => Sec5.endoOf G μ (d i)
  have hrow : IsRow G μ brow := fun i => (Sec5PolarProof.endoOf_spec G μ (hd i)).1
  set r : G.E μ := algebraMap (RatFunc Fq) (G.E μ) (algebraMap (Polynomial Fq) (RatFunc Fq) a')
  have hrc : r • c ∈ R'.R μ := Submodule.smul_mem _ r hc
  have hzero : ∀ y ∈ R'.specialSet Kb, rowMap G brow y = 0 := fun y hy =>
    QuotientProof.rowMap_eq_zero_of_mem G hG R' hrow ⟨r • c, hrc, fun i => by
      show Sec5.endoOf G μ (d i) 0 = _
      rw [(Sec5PolarProof.endoOf_spec G μ (hd i)).2]
      simp [d, r, polyToK]⟩ hy
  obtain ⟨h, hh, hxe⟩ := hx
  have hT : IsTorsionPt (C := Kb) (G.cd.ψ μ) (∑ i, psiEnd G μ (d i) (x i.1)) := by
    have h1 : rowMap G brow x = rowMap G brow t' := by
      rw [← hxe]
      show rowMap G brow (t' + h) = _
      rw [QuotientProof.rowMap_add G hrow, hzero h hh, add_zero]
    have h2 := PointClosureProof.isTorsionPt_rowMap_of_isTorsion hG hrow ht'
    rw [← h1] at h2
    exact h2
  have hsub := BdFinPsi.subst G μ a w (fun i : G.Idx μ => x i.1) b hb hrep d hd
  have hT' : IsTorsionPt (C := Kb) (G.cd.ψ μ) (∑ l, psiEnd G μ (∑ i, d i * b i l) (w l)) := by
    have hA : IsTorsionPt (C := Kb) (G.cd.ψ μ) (psiAct (G.cd.ψ μ) a (∑ i, psiEnd G μ (d i) (x i.1))) := by
      rw [BdFinPsi.psiAct_eq]
      exact BdFinPsi.torsion G μ (BdFinPsi.polyToK_mem G μ a) hT
    have := PointClosureProof.isTorsionPt_add hA (PointClosureProof.isTorsionPt_neg hsub)
    simpa using this
  have h0 := hind _ (fun l => BdFinPsi.sum_mem_endDiffs G μ _ _ fun i _ =>
    BdFinPsi.mul_mem G μ (hd i) (hb i l)) hT'
  have h0l := congrFun h0 l₀
  simp only [Pi.zero_apply, d] at h0l
  have : polyToK a' * ∑ i : G.Idx μ, (c i : Kb) * G.β i.1 * b i l₀ = 0 := by
    rw [Finset.mul_sum, ← h0l]
    refine Finset.sum_congr rfl fun i _ => by ring
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (Sec5.ThetaAlg.polyToK_ne_zero ha')
  · rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [i.2]

open Classical in
/-- The properties of a reduced basis `w` of block `λ` for one point `xp`. -/
def RedP (G : ProdModule Fq Kb) (K : IntermediateField (RatFunc Fq) Kb) (a₀ : Polynomial Fq)
    (C' : ℝ) (lam : Fin G.cd.ℓ) (xp : Fin G.n → Kb) {t : ℕ} (w : Fin t → Kb) : Prop :=
  (∀ l, w l ∈ IntermediateField.adjoin K (Set.range xp)) ∧
  (∀ i : G.Idx lam, ∃ b : Fin t → Kb, (∀ l, b l ∈ endDiffs (G.cd.ψ lam)) ∧
    IsTorsionPt (C := Kb) (G.cd.ψ lam)
      (psiAct (G.cd.ψ lam) a₀ (xp i.1) - ∑ l, psiEnd G lam (b l) (w l)) ∧
    ∀ l, absE (G.E lam) (b l) ^ (G.cd.ψ lam).r * hhatBlock G lam (w l) ≤ C' * hhat G xp) ∧
  (∀ b : Fin t → Kb, (∀ l, b l ∈ endDiffs (G.cd.ψ lam)) →
    IsTorsionPt (C := Kb) (G.cd.ψ lam) (∑ l, psiEnd G lam (b l) (w l)) → b = 0) ∧
  (∀ l, w l ∈ bSpan G lam (Finset.univ.image fun i : G.Idx lam => xp i.1))

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem RedP.cast {G : ProdModule Fq Kb} {K : IntermediateField (RatFunc Fq) Kb}
    {a₀ : Polynomial Fq} {C' : ℝ} {lam : Fin G.cd.ℓ} {xp : Fin G.n → Kb} {t t₀ : ℕ}
    {w : Fin t → Kb} (hw : RedP G K a₀ C' lam xp w) (h : t = t₀) :
    RedP G K a₀ C' lam xp (fun l : Fin t₀ => w (Fin.cast h.symm l)) := by
  subst h
  simpa using hw

omit [Fintype Fq] [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem exists_strictMono_of_infinite {N : Set ℕ} (h : N.Infinite) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, φ n ∈ N :=
  ⟨Nat.nth (· ∈ N), Nat.nth_strictMono h, Nat.nth_mem_of_infinite h⟩

/-- Reduced bases of constant rank along a subsequence. -/
theorem exists_const_rank (hred : ReducedCorStmt Fq Kb) (G : ProdModule Fq Kb)
    (hG : IsNormalized G) (hmax : HasMaxOrders G) (K : IntermediateField (RatFunc Fq) Kb)
    (hK : IsGoodField G K) (x : ℕ → Fin G.n → Kb) :
    ∃ (a₀ : Fin G.cd.ℓ → Polynomial Fq) (C' : Fin G.cd.ℓ → ℝ) (t : Fin G.cd.ℓ → ℕ)
      (φ : ℕ → ℕ) (w : ∀ lam, Fin (t lam) → ℕ → Kb), (∀ lam, a₀ lam ≠ 0) ∧ StrictMono φ ∧
      ∀ lam n, RedP G K (a₀ lam) (C' lam) lam (x (φ n)) (fun l => w lam l n) := by
  classical
  obtain ⟨a₀, C', ha₀, hR⟩ := reduced_seq hred G hG hmax K hK x
  choose t w hmem hrep hind hspan using hR
  have hRP : ∀ lam n, RedP G K (a₀ lam) (C' lam) lam (x n) (w lam n) :=
    fun lam n => ⟨hmem lam n, hrep lam n, hind lam n, hspan lam n⟩
  have hbd : ∀ lam n, t lam n < Fintype.card (G.Idx lam) + 1 := fun lam n =>
    Nat.lt_succ_of_le ((BdFinPsi.rank_le_card G lam hmax _ (w lam n) (hspan lam n)
      (hind lam n)).trans Finset.card_image_le)
  let f : ℕ → ∀ lam, Fin (Fintype.card (G.Idx lam) + 1) := fun n lam => ⟨t lam n, hbd lam n⟩
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber f
  have hinf : (f ⁻¹' {y}).Infinite := Set.infinite_coe_iff.1 hy
  obtain ⟨φ, hφ, hφN⟩ := exists_strictMono_of_infinite hinf
  have ht : ∀ lam n, t lam (φ n) = (y lam : ℕ) := fun lam n => by
    have := congrFun (hφN n) lam
    simpa [f] using congrArg Fin.val this
  refine ⟨a₀, C', fun lam => y lam, φ,
    fun lam l n => w lam (φ n) (Fin.cast (ht lam n).symm l), ha₀, hφ, fun lam n => ?_⟩
  exact (hRP lam (φ n)).cast (ht lam n)

/-- **The dichotomy** (paper l. 476-478 and "A large generator", first half). After passing to a
subsequence, the reduced bases of `cor:reduced` (applied for each `n` and block `λ` to the block-`λ`
coordinates of `x_n`, `m = n_λ`) have constant rank, and the ratios `ĥ(w)/ĥ(x_n)` converge. If one
limit were positive, the coefficient columns of these generators would be bounded, hence constant
on a further subsequence, and would span a nonzero special `H` with `H ⊆ H_{x_n}` for infinitely
many `n` ([LD, Lemma 3.1(e)]), against `hnoH`. -/
theorem exists_small_subseq (hred : ReducedCorStmt Fq Kb)
    (G : ProdModule Fq Kb) (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq)
    (hZO : H_ZywinaOpen Fq Kb) (hZS : H_ZywinaStruct Fq Kb)
    (hZN : G.cd.ℓ ≤ 1 ∨ H_ZywinaNorm Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (Cv : Set (Fin G.n → Kb)) (hC : IsIrred Cv) (hd : varDim Cv = 1) (hCK : IsDefinedOver K Cv)
    (D₀ : ℕ) (x : ℕ → Fin G.n → Kb) (hinj : Function.Injective x)
    (hopt : ∀ n, x n ∈ optimalPoints G Kb Cv) (hdeg : ∀ n, fullDeg K (x n) ≤ D₀)
    (hsep : ∀ n, Algebra.IsSeparable K (IntermediateField.adjoin K (Set.range (x n))))
    (hnoH : ∀ R : G.RelSys, 0 < R.dim → {n | SubGroupOf G R (x n)}.Finite) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (SmallData G K (x ∘ φ)) := by
  classical
  obtain ⟨a₀, C', t, φ, w, ha₀, hφ, hRP⟩ := exists_const_rank hred G hG hmax K hK x
  by_cases hsmall : ∀ lam l, Tendsto (fun n => hhatBlock G lam (w lam l n) / hhat G (x (φ n)))
      atTop (𝓝 0)
  · exact ⟨φ, hφ, ⟨⟨a₀, ha₀, C', t, w, fun lam l n => (hRP lam n).1 l,
      fun lam i n => (hRP lam n).2.1 i, fun lam n => (hRP lam n).2.2.1, hsmall⟩⟩⟩
  exfalso
  push Not at hsmall
  obtain ⟨lam, l, hl⟩ := hsmall
  set r : ℕ → ℝ := fun n => hhatBlock G lam (w lam l n) / hhat G (x (φ n)) with hrdef
  have hr0 : ∀ n, 0 ≤ r n := fun n => div_nonneg
    (ZilberPink.Infra.FFHeight.canHeight_nonneg _ _)
    (ZilberPink.Infra.FFHeight.canHeightProd_nonneg _ _)
  obtain ⟨ε, hε, hfreq⟩ : ∃ ε > 0, ∃ᶠ n in atTop, ε ≤ r n := by
    rw [Metric.tendsto_atTop] at hl
    push Not at hl
    obtain ⟨ε, hε, h⟩ := hl
    refine ⟨ε, hε, Filter.frequently_atTop.2 fun N => ?_⟩
    obtain ⟨n, hn, hd⟩ := h N
    refine ⟨n, hn, ?_⟩
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hr0 n)] at hd
  have hN₂ : {n | ε ≤ r n}.Infinite := Nat.frequently_atTop_iff_infinite.1 hfreq
  choose bb hbb hbrep hbbd using fun i n => (hRP lam n).2.1 i
  set X : ℝ := max 1 (C' lam / ε)
  have hbX : ∀ n, ε ≤ r n → ∀ i, absE (G.E lam) (bb i n l) ≤ X := by
    intro n hn i
    have hM : 0 < hhat G (x (φ n)) := by
      rcases (ZilberPink.Infra.FFHeight.canHeightProd_nonneg _ _ :
        0 ≤ hhat G (x (φ n))).lt_or_eq with h | h
      · exact h
      · exfalso
        have h' : hhat G (x (φ n)) = 0 := h.symm
        have : r n = 0 := by simp only [hrdef]; rw [h', div_zero]
        linarith
    have hw : ε * hhat G (x (φ n)) ≤ hhatBlock G lam (w lam l n) := by
      have := (le_div_iff₀ hM).1 hn
      linarith
    have hA0 : 0 ≤ absE (G.E lam) (bb i n l) ^ (G.cd.ψ lam).r :=
      pow_nonneg (Sec5.absE_nonneg _ _) _
    have hpow : absE (G.E lam) (bb i n l) ^ (G.cd.ψ lam).r ≤ C' lam / ε := by
      rw [le_div_iff₀ hε]
      have h1 := hbbd i n l
      have h2 : absE (G.E lam) (bb i n l) ^ (G.cd.ψ lam).r * (ε * hhat G (x (φ n))) ≤
          C' lam * hhat G (x (φ n)) :=
        (mul_le_mul_of_nonneg_left hw hA0).trans h1
      have h3 : (absE (G.E lam) (bb i n l) ^ (G.cd.ψ lam).r * ε) * hhat G (x (φ n)) ≤
          C' lam * hhat G (x (φ n)) := by linarith [h2]
      exact le_of_mul_le_mul_right h3 hM
    by_cases h1 : absE (G.E lam) (bb i n l) ≤ 1
    · exact h1.trans (le_max_left _ _)
    · push Not at h1
      exact ((le_self_pow₀ h1.le (G.cd.ψ lam).r_pos.ne').trans hpow).trans (le_max_right _ _)
  set F := {d : Kb | d ∈ endDiffs (G.cd.ψ lam) ∧ absE (G.E lam) d ≤ X}
  have hF : F.Finite := Rigid.finite_endDiffs_absE_le_proof G lam X
  haveI : Finite F := hF.to_subtype
  haveI : Infinite {n // ε ≤ r n} := hN₂.to_subtype
  let g : {n // ε ≤ r n} → (G.Idx lam → F) := fun n i => ⟨bb i n l, hbb i n l, hbX n n.2 i⟩
  obtain ⟨β, hβ⟩ := Finite.exists_infinite_fiber g
  have hN₃ : (Subtype.val '' (g ⁻¹' {β})).Infinite :=
    (Set.infinite_coe_iff.1 hβ).image Subtype.val_injective.injOn
  obtain ⟨n₀, hn₀⟩ := hN₃.nonempty
  obtain ⟨n₀', hn₀', rfl⟩ := hn₀
  obtain ⟨i₀, hi₀⟩ := BdFinPsi.col_ne_zero G lam (a₀ lam) (ha₀ lam) (fun l => w lam l n₀'.1)
    (fun i : G.Idx lam => x (φ n₀'.1) i.1) (hRP lam n₀'.1).2.2.2 (hRP lam n₀'.1).2.2.1
    (fun i => bb i n₀'.1) (fun i => hbb i n₀'.1) (fun i => hbrep i n₀'.1) l
  have hcol : ∀ n ∈ Subtype.val '' (g ⁻¹' {β}), ∀ i, bb i n l = (β i : Kb) := by
    rintro _ ⟨n, hn, rfl⟩ i
    have := congrFun hn i
    exact congrArg Subtype.val this
  let col : Fin G.n → Kb := fun j => if h : G.cd.cls j = lam then (β ⟨j, h⟩ : Kb) else 0
  have hdim : 0 < (colRel G lam col).dim := by
    refine colRel_dim_pos G lam col (fun j hj => by simp [col, hj]) ⟨i₀.1, ?_⟩
    simp only [col, dif_pos i₀.2]
    rw [← hcol _ ⟨n₀', hn₀', rfl⟩]
    exact hi₀
  have hsg : ∀ n ∈ Subtype.val '' (g ⁻¹' {β}), SubGroupOf G (colRel G lam col) (x (φ n)) := by
    intro n hn
    have h := large_gives_H G hG hmax lam (a₀ lam) (fun l => w lam l n) (x (φ n))
      (fun i => bb i n) (fun i => hbb i n) (fun i => hbrep i n) (hRP lam n).2.2.1 l
    have hc : (fun j => if h : G.cd.cls j = lam then bb ⟨j, h⟩ n l else 0) = col := by
      funext j
      by_cases h : G.cd.cls j = lam
      · simp only [col, dif_pos h]; exact hcol n hn _
      · simp only [col, dif_neg h]
    rwa [hc] at h
  refine (Set.Infinite.mono ?_ (hN₃.image hφ.injective.injOn)) (hnoH _ hdim)
  rintro _ ⟨n, hn, rfl⟩
  exact hsg n hn

/-- **All generators small** (paper l. 482, from "Choose `a ∈ A ∖ {0}`" on). Given small reduced
bases, `C` is a translate of a special subgroup of positive dimension. Route: `z_n = Φ_a(x_n)` has
coordinates `Φ^{k_n}(u) + r` in `O_{K,S}[w_n]`; a blockwise matrix `U` splits `U(z) = (s, y)` with
`𝔥(s) = 0` and `[y]` blockwise independent, `ℓ ≥ 1`; `MovingStmt` excludes `ℓ ≥ 2` and, for `ℓ = 1`,
shows every `s_m` algebraic over `K`, hence constant on a subsequence (Łoś); so the closure of
`UΦ_a(C)` is a line `{s⁰} × ψ_{λ₀}` and `C` is a translate of a one-dimensional special subgroup
([LD, Lemma 3.1(b)]). -/
theorem small_endgame (hmov : MovingStmt Fq Kb)
    (G : ProdModule Fq Kb) (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq)
    (hZO : H_ZywinaOpen Fq Kb) (hZS : H_ZywinaStruct Fq Kb)
    (hZN : G.cd.ℓ ≤ 1 ∨ H_ZywinaNorm Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (Cv : Set (Fin G.n → Kb)) (hC : IsIrred Cv) (hd : varDim Cv = 1) (hCK : IsDefinedOver K Cv)
    (D₀ : ℕ) (x : ℕ → Fin G.n → Kb) (hinj : Function.Injective x)
    (hopt : ∀ n, x n ∈ optimalPoints G Kb Cv) (hdeg : ∀ n, fullDeg K (x n) ≤ D₀)
    (hsep : ∀ n, Algebra.IsSeparable K (IntermediateField.adjoin K (Set.range (x n))))
    (hS : SmallData G K x) :
    ∃ (y : Fin G.n → Kb) (R : G.RelSys), 1 ≤ R.dim ∧ Cv = transl y (R.specialSet Kb) := by
  exact BdFinEndgame.small_endgame_proof hmov G hP hT hZO hZS hZN hG hmax K hK Cv hC hd hCK D₀ x
    hinj hopt hdeg hsep hS

/-- **All generators small: `C` is weakly special** (paper l. 476-482 without the parts covered by
`bdfin_large` and by `bdfin_small`). An injective sequence of optimal points of `C` with `K(x_n)/K`
separable of degree `≤ D₀`, such that every nonzero special subgroup lies in `H_{x_n}` for finitely
many `n` only, forces `C` to be a translate of a special subgroup of positive dimension.
Route: `𝒰` nonprincipal, `M_n → ∞` (Northcott: injective sequence of bounded degree),
reduced bases `w_{λ,l,n}` of the `B_λ`-modules `P_{λ,n}` generated by the block-`λ` coordinates of
`x_n` (`ReducedCorStmt` with `m = n_λ`), `ĥ(w) = O(M_n)`; a generator with `ĥ(w)/M_n ↛ 0` along `𝒰`
gives constant coefficient columns spanning a nonzero special `H ⊆ H_{x_n}` for `𝒰`-most `n`
([LD, Lemma 3.1(e)]), excluded by `hnoH`; so all generators are small. Then `z_n = Φ_a(x_n)` has
coordinates `Φ^{k_n}(u) + r` in `O_{K,S}[w_n]`; a blockwise matrix `U` splits `U(z) = (s, y)` with
`𝔥(s) = 0` and `[y]` blockwise independent, `ℓ ≥ 1`; `MovingStmt` excludes `ℓ ≥ 2` and, for `ℓ = 1`,
gives that every `s_m` is algebraic over `K`, hence constant for `𝒰`-most `n` (Łoś); so the closure
of `UΦ_a(C)` is a line `{s⁰} × ψ_{λ₀}` and `C` is a translate of a one-dimensional special subgroup
([LD, Lemma 3.1(b)]). -/
theorem small_weaklySpecial (hred : ReducedCorStmt Fq Kb) (hmov : MovingStmt Fq Kb)
    (G : ProdModule Fq Kb) (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq)
    (hZO : H_ZywinaOpen Fq Kb) (hZS : H_ZywinaStruct Fq Kb)
    (hZN : G.cd.ℓ ≤ 1 ∨ H_ZywinaNorm Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (Cv : Set (Fin G.n → Kb)) (hC : IsIrred Cv) (hd : varDim Cv = 1) (hCK : IsDefinedOver K Cv)
    (D₀ : ℕ) (x : ℕ → Fin G.n → Kb) (hinj : Function.Injective x)
    (hopt : ∀ n, x n ∈ optimalPoints G Kb Cv) (hdeg : ∀ n, fullDeg K (x n) ≤ D₀)
    (hsep : ∀ n, Algebra.IsSeparable K (IntermediateField.adjoin K (Set.range (x n))))
    (hnoH : ∀ R : G.RelSys, 0 < R.dim → {n | SubGroupOf G R (x n)}.Finite) :
    ∃ (y : Fin G.n → Kb) (R : G.RelSys), 1 ≤ R.dim ∧ Cv = transl y (R.specialSet Kb) := by
  obtain ⟨φ, hφ, ⟨hS⟩⟩ := exists_small_subseq hred G hP hT hZO hZS hZN hG hmax K hK Cv hC hd hCK
    D₀ x hinj hopt hdeg hsep hnoH
  exact small_endgame hmov G hP hT hZO hZS hZN hG hmax K hK Cv hC hd hCK D₀ (x ∘ φ)
    (hinj.comp hφ.injective) (fun n => hopt (φ n)) (fun n => hdeg (φ n)) (fun n => hsep (φ n)) hS

/-- **No fixed special subgroup** (paper l. 476-482). With `small_weaklySpecial`, `C` is a
translate of a positive-dimensional special subgroup, so it has no optimal point
([LD, Lemma 4.4], `wslocus_optimal_proof`), against `x_0 ∈ Opt_0(C)`. -/
theorem bdfin_small (hred : ReducedCorStmt Fq Kb) (hmov : MovingStmt Fq Kb)
    (G : ProdModule Fq Kb) (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq)
    (hZO : H_ZywinaOpen Fq Kb) (hZS : H_ZywinaStruct Fq Kb)
    (hZN : G.cd.ℓ ≤ 1 ∨ H_ZywinaNorm Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (Cv : Set (Fin G.n → Kb)) (hC : IsIrred Cv) (hd : varDim Cv = 1) (hCK : IsDefinedOver K Cv)
    (D₀ : ℕ) (x : ℕ → Fin G.n → Kb) (hinj : Function.Injective x)
    (hopt : ∀ n, x n ∈ optimalPoints G Kb Cv) (hdeg : ∀ n, fullDeg K (x n) ≤ D₀)
    (hsep : ∀ n, Algebra.IsSeparable K (IntermediateField.adjoin K (Set.range (x n))))
    (hnoH : ∀ R : G.RelSys, 0 < R.dim → {n | SubGroupOf G R (x n)}.Finite) : False := by
  obtain ⟨y, R, hR, hCy⟩ := small_weaklySpecial hred hmov G hP hT hZO hZS hZN hG hmax K hK Cv hC hd
    hCK D₀ x hinj hopt hdeg hsep hnoH
  have hx0 := hopt 0
  have hws : x 0 ∈ wsLocus G Kb Cv :=
    ⟨y, R, hR, hCy ▸ hx0.2.1 rfl, hCy.symm.subset⟩
  exact Set.disjoint_left.1 (ZilberPinkLowDim.wslocus_optimal_proof G hP hT Cv hC) hx0 hws

omit [Fintype Fq] [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- `IsDefinedOver` is monotone in the field. -/
theorem isDefinedOver_mono {K K' : IntermediateField (RatFunc Fq) Kb} (h : K ≤ K') {σ : Type*}
    {V : Set (σ → Kb)} (hV : IsDefinedOver K V) : IsDefinedOver K' V := by
  obtain ⟨S, hS, rfl⟩ := hV
  exact ⟨S, fun f hf m => h (hS f hf m), rfl⟩

/-- The induction step: `thm:bdfin` for `G`, given it in smaller dimension. -/
theorem bdfin_step (hred : ReducedCorStmt Fq Kb) (hmov : MovingStmt Fq Kb)
    (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hZO : H_ZywinaOpen Fq Kb)
    (hZS : H_ZywinaStruct Fq Kb) (G : ProdModule Fq Kb) (IH : BdfinBelow Fq Kb G.n) :
    BdfinFor Fq Kb G := by
  intro hZN hG hmax K hK Cv hC hd hCK D₀
  by_contra hinf0
  have hinf := Set.infinite_coe_iff.2 hinf0
  let e := Infinite.natEmbedding {x | x ∈ optimalPoints G Kb Cv ∧ fullDeg K x ≤ D₀}
  let x : ℕ → Fin G.n → Kb := fun n => (e n : Fin G.n → Kb)
  have hinj : Function.Injective x := fun a b hab => e.injective (Subtype.ext hab)
  have hmem : ∀ n, x n ∈ optimalPoints G Kb Cv ∧ fullDeg K (x n) ≤ D₀ := fun n => (e n).2
  by_cases hH : ∃ R : G.RelSys, 0 < R.dim ∧ {n | SubGroupOf G R (x n)}.Infinite
  · obtain ⟨R, hR, hinfR⟩ := hH
    have hfin := bdfin_large G hP hT hZO hZS hZN hG hmax IH K hK Cv hC hd hCK D₀ R hR
    refine hinfR (Set.Finite.of_finite_image ?_ hinj.injOn)
    refine hfin.subset ?_
    rintro _ ⟨n, hn, rfl⟩
    exact ⟨(hmem n).1, (hmem n).2, hn⟩
  · push Not at hH
    obtain ⟨K', hKK', hK', hsep⟩ := bdfin_sep_field G K hK D₀
    exact bdfin_small hred hmov G hP hT hZO hZS hZN hG hmax K' hK' Cv hC hd
      (isDefinedOver_mono hKK' hCK) D₀ x hinj (fun n => (hmem n).1)
      (fun n => (hsep (x n) (hmem n).2).1) (fun n => (hsep (x n) (hmem n).2).2)
      (fun R hR => hH R hR)

/-- **`thm:bdfin`** from `cor:reduced` and `prop:moving`. -/
theorem bdfin_of_deps (hred : ReducedCorStmt Fq Kb) (hmov : MovingStmt Fq Kb) :
    BdfinStmt Fq Kb := by
  intro G hP hT hZO hZS hZN hG hmax K hK Cv hC hd hCK D₀
  have key : ∀ n : ℕ, BdfinBelow Fq Kb n := by
    intro n
    induction n with
    | zero => intro G' h; exact absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro G' hG'
      rcases Nat.lt_succ_iff_lt_or_eq.1 hG' with h | h
      · exact ih G' h
      · exact bdfin_step hred hmov hP hT hZO hZS G' (h ▸ ih)
  exact key (G.n + 1) G (Nat.lt_succ_self _) hZN hG hmax K hK Cv hC hd hCK D₀

end

end ZilberPinkCurves.BdFin
