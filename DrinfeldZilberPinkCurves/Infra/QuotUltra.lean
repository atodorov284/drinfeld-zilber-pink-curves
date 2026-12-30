module

public import DrinfeldZilberPinkCurves.Infra.Hnorm

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-!
# Transfer of `A_∞[y] = u` through the quotient map (leaf D-QUOT)

Manuscript l. 383 ("Then `A'[z] = A' N_π [y] = A_∞[y]`"). The quotient map `π` is given by rows of
endomorphisms `N_{k j}`, so `[π y]_k = ∑_j ψ(N_{k j}) [y_j]` exactly in `𝒦` (`exact_rel`). If the
rows satisfy `∑_k Θ(A'_{l k}) ψ(N_{k j}) = Θ(A_{l j})` in `𝕃` (the identity `A_∞ = A' N_π` read
through the ring map `Θ`), then `A_l[y] = u_l` implies `A'_l[π y] = u_l` (`rowEqU_transfer`): left
`𝕃`-combinations of relations are relations (`Hnorm.isZero_smul'`). Also `𝔥([π y]) < ∞`
(`hgt_polyMap_lt_top`).
-/

universe v w

namespace ZilberPinkCurves.QuotUltra

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5 ZilberPinkLowDim.Sec9Draft Filter
open scoped ENNReal Topology

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

local notation "hS" => ZilberPink.Infra.FFHeight.stdHeight Fq Kb

variable (p : ℕ) [Fact p.Prime] [CharP Kb p] [PerfectRing Kb p] (w : ℕ) (U : Ultrafilter ℕ)
  (M : ℕ → ℝ)

/-! ## 1. Relations with coefficients in `𝕃` -/

theorem isZ_add (hU : UltraSetting U M) {ι : Type*} [Fintype ι] (R S : ι → LL p U (Kb := Kb))
    (x : ι → Kst (Kb := Kb) U) (hR : IsZeroInCompl hS M U R x) (hS' : IsZeroInCompl hS M U S x) :
    IsZeroInCompl hS M U (R + S) x := by
  unfold IsZeroInCompl at *
  have hsum := hR.add hS'
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun N => zero_le)
    (fun N => ?_)
  have : ∑ l, truncApply ((R + S) l) N (x l) =
      ∑ l, truncApply (R l) N (x l) + ∑ l, truncApply (S l) N (x l) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [truncApply, add_mul, Finset.sum_add_distrib]
  rw [this]
  exact Sec9Proofs.frakH_add_le (Fq := Fq) U M hU.2.1 _ _

theorem isZ_zero {ι : Type*} [Fintype ι] (x : ι → Kst (Kb := Kb) U) :
    IsZeroInCompl hS M U (0 : ι → LL p U (Kb := Kb)) x := by
  unfold IsZeroInCompl
  have h : ∀ N, ∑ l, truncApply ((0 : ι → LL p U (Kb := Kb)) l) N (x l) = 0 := by
    intro N; simp [truncApply]
  simp only [h, Sec9Proofs.frakH_zero (Fq := Fq) U M]
  exact tendsto_const_nhds

theorem isZ_sum (hU : UltraSetting U M) {ι κ : Type*} [Fintype ι] (x : ι → Kst (Kb := Kb) U)
    (t : Finset κ) (F : κ → ι → LL p U (Kb := Kb)) (hF : ∀ k ∈ t, IsZeroInCompl hS M U (F k) x) :
    IsZeroInCompl hS M U (∑ k ∈ t, F k) x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using isZ_zero p U M x
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact isZ_add p U M hU _ _ x (hF a (Finset.mem_insert_self a t))
      (ih fun k hk => hF k (Finset.mem_insert_of_mem hk))

theorem isZ_ext {ι κ : Type*} [Fintype ι] [Fintype κ] (R : ι → LL p U (Kb := Kb))
    (x : ι → Kst (Kb := Kb) U) (x' : κ → Kst (Kb := Kb) U) (hR : IsZeroInCompl hS M U R x) :
    IsZeroInCompl hS M U (Sum.elim R 0) (Sum.elim x x') := by
  unfold IsZeroInCompl at *
  refine hR.congr fun N => ?_
  congr 1
  rw [Fintype.sum_sum_type]
  simp [truncApply]

theorem truncApply_one (N : ℕ) (x : Kst (Kb := Kb) U) :
    truncApply (1 : LL p U (Kb := Kb)) N x = x := by
  unfold truncApply
  rw [SkewLaurent.coeff_one, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_Icc.2 ⟨by omega, by omega⟩) h

/-- A series with coefficients in `F_0` maps `{𝔥 < ∞}` to itself (each partial sum). -/
theorem frakH_trunc_lt_top (hU : UltraSetting U M) (f : LL p U (Kb := Kb))
    (hf : f ∈ Sec9RowsStable.L0 Fq p U M hU) (N : ℕ) (y : Kst (Kb := Kb) U)
    (hy : frakH hS M U y < ⊤) : frakH hS M U (truncApply f N y) < ⊤ := by
  unfold truncApply
  refine (Sec9RowsStable.frakH_sum_le U M hU _ _).trans_lt (ENNReal.sum_lt_top.2 fun k _ => ?_)
  refine (Sec9RowsStable.frakH_term_le p U M hU _ _ (hf k) k).trans_lt
    (ENNReal.mul_lt_top (ENNReal.zpow_lt_top (Sec9RowsStable.p_ne_zero' p)
      (Sec9RowsStable.p_ne_top' p) _) hy)

/-! ## 2. The quotient map in `𝒦` -/

variable (G G' : ProdModule Fq Kb)

/-- `[π y]_k = ∑_j ψ(N_{k j})[y_j]` exactly, for large truncations. -/
theorem exact_rel (hq : Fintype.card Fq = p ^ w) (π : Fin G'.n → MvPolynomial (Fin G.n) Kb)
    (Nk : Fin G'.n → Fin G.n → ℕ → Kb) (D : ℕ) (hNk : ∀ k j e, D < e → Nk k j e = 0)
    (hπ : ∀ y k, polyMap π Kb y k = ∑ j, evalAdd (Fintype.card Fq) (Nk k j) (y j))
    (y : ℕ → Fin G.n → Kb) (k : Fin G'.n) (N : ℕ) (hN : w * D ≤ N) :
    ∑ j, truncApply (embedL p w (Kst (Kb := Kb) U) (addSkew p w (Nk k j))) N (uPt U G y j) =
      uPt U G' (fun i => polyMap π Kb (y i)) k := by
  have hw : 0 < w := Hnorm.w_pos p w hq
  have hterm : ∀ j, truncApply (embedL p w (Kst (Kb := Kb) U) (addSkew p w (Nk k j))) N
      (uPt U G y j) = Ultraproduct.mk U (fun _ : ℕ => Kb)
        (fun i => evalAdd (Fintype.card Fq) (Nk k j) (y i j)) := by
    intro j
    rw [Sec9Algind.truncApply_embedL_addSkew p w U hw _ D (hNk k j) N hN, ← hq]
    exact Sec9Wiring.evalAdd_mk (Fq := Fq) U (hNk k j) _
  rw [Finset.sum_congr rfl fun j _ => hterm j, ← map_sum]
  unfold uPt
  congr 1
  funext i
  show _ = polyMap π Kb (y i) k
  rw [Finset.sum_apply, hπ]

/-- `𝔥([π y]) < ∞` if `𝔥([y]) < ∞`. -/
theorem hgt_polyMap_lt_top (hq : Fintype.card Fq = p ^ w) (hU : UltraSetting U M)
    (π : Fin G'.n → MvPolynomial (Fin G.n) Kb)
    (Nk : Fin G'.n → Fin G.n → ℕ → Kb) (D : ℕ) (hNk : ∀ k j e, D < e → Nk k j e = 0)
    (hπ : ∀ y k, polyMap π Kb y k = ∑ j, evalAdd (Fintype.card Fq) (Nk k j) (y j))
    (y : ℕ → Fin G.n → Kb) (hy : ∀ j, hgt (Fq := Fq) U M (uPt U G y j) < ⊤) (k : Fin G'.n) :
    hgt (Fq := Fq) U M (uPt U G' (fun i => polyMap π Kb (y i)) k) < ⊤ := by
  rw [← exact_rel p w U G G' hq π Nk D hNk hπ y k (w * D) le_rfl]
  refine (Sec9RowsStable.frakH_sum_le U M hU _ _).trans_lt (ENNReal.sum_lt_top.2 fun j _ => ?_)
  exact frakH_trunc_lt_top p U M hU _ (Sec9RowsStable.embedL_mem_L0 p w U M hU _) _ _ (hy j)

/-- **Transfer of `b[y] = [v]` through `π`**: if `∑_k Θ(b'_k) ψ(N_{k j}) = Θ(b_j)` in `𝕃`, then
`b[y] = [v]` implies `b'[π y] = [v]`. -/
theorem rowEqU_transfer (hq : Fintype.card Fq = p ^ w) (hU : UltraSetting U M)
    (π : Fin G'.n → MvPolynomial (Fin G.n) Kb)
    (Nk : Fin G'.n → Fin G.n → ℕ → Kb) (D : ℕ) (hNk : ∀ k j e, D < e → Nk k j e = 0)
    (hπ : ∀ y k, polyMap π Kb y k = ∑ j, evalAdd (Fintype.card Fq) (Nk k j) (y j))
    {lam : Fin G.cd.ℓ} (b : G.Idx lam → Einf G lam) {lam' : Fin G'.cd.ℓ}
    (b' : G'.Idx lam' → Einf G' lam')
    (hSr : ∀ j, ∑ k, rowLL p w U G' b' k * embedL p w (Kst (Kb := Kb) U) (addSkew p w (Nk k j)) =
      rowLL p w U G b j)
    (y : ℕ → Fin G.n → Kb) (hy : ∀ j, hgt (Fq := Fq) U M (uPt U G y j) < ⊤) (v : ℕ → Kb)
    (h : RowEqU p w U M G b y v) :
    RowEqU p w U M G' b' (fun i => polyMap π Kb (y i)) v := by
  classical
  set Nser : Fin G'.n → Fin G.n → LL p U (Kb := Kb) := fun k j =>
    embedL p w (Kst (Kb := Kb) U) (addSkew p w (Nk k j)) with hNser
  set xW : Fin G'.n ⊕ Fin G.n → Kst (Kb := Kb) U :=
    Sum.elim (uPt U G' (fun i => polyMap π Kb (y i))) (uPt U G y) with hxW
  have hxWh : ∀ j, hgt (Fq := Fq) U M (xW j) < ⊤ := by
    rintro (k | j)
    · exact hgt_polyMap_lt_top p w U M G G' hq hU π Nk D hNk hπ y hy k
    · exact hy j
  set ρ : Fin G'.n → Fin G'.n ⊕ Fin G.n → LL p U (Kb := Kb) := fun k =>
    Sum.elim (fun k' => if k' = k then 1 else 0) (fun j => -Nser k j) with hρ
  have hρz : ∀ k, IsZeroInCompl hS M U (ρ k) xW := by
    intro k
    unfold IsZeroInCompl
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (w * D)] with N hN
    rw [Fintype.sum_sum_type]
    simp only [hρ, hxW, Sum.elim_inl, Sum.elim_inr, Hnorm.truncApply_neg, Finset.sum_neg_distrib]
    have h1 : ∑ k', truncApply (if k' = k then (1 : LL p U (Kb := Kb)) else 0) N
        (uPt U G' (fun i => polyMap π Kb (y i)) k') = uPt U G' (fun i => polyMap π Kb (y i)) k := by
      rw [Finset.sum_eq_single k]
      · rw [if_pos rfl, truncApply_one]
      · intro k' _ hk'; rw [if_neg hk']; simp [truncApply]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [h1, exact_rel p w U G G' hq π Nk D hNk hπ y k N hN, add_neg_cancel,
      Sec9Proofs.frakH_zero (Fq := Fq) U M]
  have hL0 : ∀ k j, ρ k j ∈ Sec9RowsStable.L0 Fq p U M hU := by
    intro k j
    rcases j with k' | j
    · simp only [hρ, Sum.elim_inl]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · exact neg_mem (Sec9RowsStable.embedL_mem_L0 p w U M hU _)
  set comb : Fin G'.n ⊕ Fin G.n → LL p U (Kb := Kb) :=
    ∑ k, fun j => rowLL p w U G' b' k * ρ k j with hcomb
  have hcombz : IsZeroInCompl hS M U comb xW :=
    isZ_sum p U M hU xW _ _ fun k _ =>
      Hnorm.isZero_smul' p U M hU _ (Hnorm.rowLL_mem_L0 G' p w U M hU _ k) _ (hL0 k) xW hxWh (hρz k)
  set V : (Fin G'.n ⊕ Fin G.n) ⊕ Unit → Kst (Kb := Kb) U :=
    Sum.elim xW (fun _ => uSeq U v) with hV
  have hc1 := isZ_ext p U M comb xW (fun _ : Unit => uSeq U v) hcombz
  set α : (Fin G'.n ⊕ Fin G.n) ⊕ Unit → LL p U (Kb := Kb) :=
    Sum.elim (Sum.elim 0 (rowLL p w U G b)) (fun _ => -1) with hα
  have hαz : IsZeroInCompl hS M U α V := by
    unfold RowEqU IsZeroInCompl at h
    unfold IsZeroInCompl
    refine h.congr fun N => ?_
    congr 1
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [hα, hV, hxW, truncApply]
  have htot := isZ_add p U M hU _ _ V hc1 hαz
  have hfun : Sum.elim comb 0 + α =
      Sum.elim (Sum.elim (rowLL p w U G' b') 0) (fun _ => -1) := by
    funext j
    rcases j with (k | j) | u
    · simp only [Pi.add_apply, Sum.elim_inl, hα, hcomb, Finset.sum_apply, hρ]
      rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'; simp [Ne.symm hk']
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, hα, hcomb, Finset.sum_apply, hρ,
        mul_neg, Finset.sum_neg_distrib]
      rw [show (∑ k, rowLL p w U G' b' k * Nser k j) = rowLL p w U G b j from hSr j]
      simp
    · simp [hα]
  rw [hfun] at htot
  unfold RowEqU IsZeroInCompl
  unfold IsZeroInCompl at htot
  refine htot.congr fun N => ?_
  congr 1
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [hV, hxW, truncApply]

end

end ZilberPinkCurves.QuotUltra
