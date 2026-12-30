module

public import DrinfeldZilberPinkCurves.Infra.QuotCoreQ
public import DrinfeldZilberPinkCurves.Infra.EinfTransport
public import DrinfeldZilberPinkCurves.Infra.IotaHom
public import DrinfeldZilberPinkCurves.Infra.Hnorm
public import DrinfeldZilberPinkCurves.Infra.IndepRel
public import DrinfeldZilberPinkLowDim.Proofs.Polar

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

/-!
# The rows `A'` of `lem:quotient` (leaf D-QUOT, `core_rows`)

Manuscript l. 383: "the rows of `A_∞` lie in its span over the `E_{λ,∞}`, which gives `A'`", the
rank of `ι(A')` and the kernel of `ι(A')`. The coefficients of `A_∞` in the basis `diff(N_k)` of the
minimal row space `D_λ` are moved to `E_{λ,∞}` of `G'` by `EinfTransport.einf_transport`.
-/

universe v w z

namespace ZilberPinkCurves.QuotCoreRows

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5 ZilberPinkLowDim.Sec9Draft ZilberPinkCurves.QuotCoreQ

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

variable (G : ProdModule Fq Kb) (p : ℕ) [Fact p.Prime] [CharP Kb p] [PerfectRing Kb p] (w : ℕ)

/-- **Descent of a span membership along a pivot basis.** If `W ⊆ E^I` has pivots `P` with pivot
rows `c_p`, and `w ∈ F^I` is such that `ι(w)` is killed by every `v ∈ K^I` killed by `W`, then
`w = ∑_{p ∈ P} w_p c_p` (so `w` lies in the `F`-span of `W`). -/
theorem descent {E F K : Type*} [Field E] [Field F] [Field K] (ι : F →+* K) (κ : E →+* F)
    (ιE : E →+* K) (hι : ∀ c, ι (κ c) = ιE c) {I : Type*} [Fintype I] [DecidableEq I]
    (W : Submodule E (I → E)) (P : Finset I) (hcard : P.card = Module.finrank E W)
    (cP : I → I → E) (hcW : ∀ p ∈ P, cP p ∈ W) (hc1 : ∀ p ∈ P, cP p p = 1)
    (hc0 : ∀ p ∈ P, ∀ p' ∈ P, p' ≠ p → cP p p' = 0)
    (w : I → F) (h : ∀ v : I → K, (∀ c ∈ W, ∑ i, ιE (c i) * v i = 0) → ∑ i, ι (w i) * v i = 0) :
    ∀ i, w i = ∑ p ∈ P, w p * κ (cP p i) := by
  classical
  -- the pivot rows span `W`
  have hspan : ∀ c ∈ W, ∀ i, c i = ∑ p ∈ P, c p * cP p i := by
    intro c hc
    let b : P → W := fun p => ⟨cP p.1, hcW p.1 p.2⟩
    have hli : LinearIndependent E b := by
      rw [Fintype.linearIndependent_iff]
      intro g hg p
      have := congrArg (fun x : W => (x : I → E) p.1) hg
      simp only [b, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Submodule.coe_zero, Pi.zero_apply] at this
      rw [Finset.sum_eq_single p] at this
      · rwa [hc1 p.1 p.2, mul_one] at this
      · intro p' _ hp'
        rw [hc0 p'.1 p'.2 p.1 p.2 (fun h => hp' (Subtype.ext h).symm), mul_zero]
      · intro h'; exact absurd (Finset.mem_univ p) h'
    have htop := hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_coe, hcard])
    have hmem : (⟨c, hc⟩ : W) ∈ Submodule.span E (Set.range b) := by rw [htop]; trivial
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hmem
    have hct : ∀ i, c i = ∑ p : P, t p * cP p.1 i := by
      intro i
      have := congrArg (fun x : W => (x : I → E) i) ht
      simpa [b, Finset.sum_apply] using this.symm
    have htp : ∀ p : P, t p = c p.1 := by
      intro p
      rw [hct p.1, Finset.sum_eq_single p]
      · rw [hc1 p.1 p.2, mul_one]
      · intro p' _ hp'
        rw [hc0 p'.1 p'.2 p.1 p.2 (fun h => hp' (Subtype.ext h).symm), mul_zero]
      · intro h'; exact absurd (Finset.mem_univ p) h'
    intro i
    rw [hct i, ← Finset.sum_coe_sort P]
    exact Finset.sum_congr rfl fun p _ => by rw [htp p]
  set u : I → F := fun i => w i - ∑ p ∈ P, w p * κ (cP p i) with hu
  have hup : ∀ p ∈ P, u p = 0 := by
    intro p hp
    simp only [hu]
    rw [Finset.sum_eq_single p, hc1 p hp, map_one, mul_one, sub_self]
    · intro p' hp' hne; rw [hc0 p' hp' p hp (Ne.symm hne), map_zero, mul_zero]
    · intro h'; exact absurd hp h'
  have hann : ∀ v : I → K, (∀ c ∈ W, ∑ i, ιE (c i) * v i = 0) → ∑ i, ι (u i) * v i = 0 := by
    intro v hv
    simp only [hu, map_sub, map_sum, map_mul, hι, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [Finset.sum_comm, h v hv, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun p hp => ?_
    simp only [mul_assoc]
    rw [← Finset.mul_sum, hv _ (hcW p hp), mul_zero]
  intro i0
  by_cases hi0 : i0 ∈ P
  · exact sub_eq_zero.1 (hup i0 hi0)
  · let v : I → K := fun i => if i = i0 then 1 else if i ∈ P then -ιE (cP i i0) else 0
    have hv : ∀ c ∈ W, ∑ i, ιE (c i) * v i = 0 := by
      intro c hc
      have hterm : ∀ i, ιE (c i) * v i = (if i = i0 then ιE (c i0) else 0) +
          (if i ∈ P then -(ιE (c i) * ιE (cP i i0)) else 0) := by
        intro i
        by_cases h : i = i0
        · subst h; simp [v, hi0]
        · simp only [v, if_neg h, zero_add]
          split_ifs <;> ring
      have hsplit : ∑ i, ιE (c i) * v i = ιE (c i0) - ∑ p ∈ P, ιE (c p) * ιE (cP p i0) := by
        rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, Finset.sum_ite_eq',
          if_pos (Finset.mem_univ _), ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.univ_inter, Finset.sum_neg_distrib, ← sub_eq_add_neg]
      rw [hsplit, hspan c hc i0, map_sum]
      simp only [map_mul, sub_self]
    have := hann v hv
    rw [Finset.sum_eq_single i0] at this
    · simp only [v, if_pos rfl, mul_one] at this
      exact sub_eq_zero.1 (ι.injective (by rw [this, map_zero]))
    · intro i _ hi
      simp only [v, if_neg hi]
      split_ifs with hiP
      · rw [hup i hiP, map_zero, zero_mul]
      · rw [mul_zero]
    · intro h'; exact absurd (Finset.mem_univ i0) h'

theorem core_rows_proof {Ki : Type z} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
    [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]
    (hq : Fintype.card Fq = p ^ w) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (qQ : Fin G.n → Bool) (U : Ultrafilter ℕ) (S : Fin G.cd.ℓ → ℕ)
    (A : ∀ lam, Fin (S lam) → G.Idx lam → Einf G lam)
    (hAid : ∀ lam, ∃ e : Fin (S lam) ↪ G.Idx lam, (∀ b, qQ (e b).1 = false) ∧
        ∀ a b, A lam a (e b) = if a = b then 1 else 0)
    (D : ∀ lam, Submodule (G.E lam) (G.Idx lam → G.E lam)) (hDJ : ∀ lam, JSupp G qQ lam (D lam))
    (hDA : ∀ lam a, A lam a ∈ spanInf G (D lam))
    (hDmin : ∀ lam (D' : Submodule (G.E lam) (G.Idx lam → G.E lam)), JSupp G qQ lam D' →
        (∀ a, A lam a ∈ spanInf G D') → Module.finrank (G.E lam) (D lam) ≤ Module.finrank (G.E lam) D')
    (G' : ProdModule Fq Kb) (hG' : IsNormalized G') (hmax' : HasMaxOrders G') (hβ' : ∀ k, G'.β k = 1)
    (lamOf : Fin G'.n → Fin G.cd.ℓ) (clsOf : Fin G.cd.ℓ → Fin G'.cd.ℓ)
    (Nk : Fin G'.n → Fin G.n → ℕ → Kb)
    (hcls : ∀ k, G'.cd.cls k = clsOf (lamOf k)) (hψ : ∀ k, G'.cd.ψ (G'.cd.cls k) = G.cd.ψ (lamOf k))
    (hex : ∀ lam, D lam ≠ ⊥ → ∃ k, lamOf k = lam)
    (hclsinj : ∀ k lam, D lam ≠ ⊥ → G'.cd.cls k = clsOf lam → lamOf k = lam)
    (hNz : ∀ k j, G.cd.cls j ≠ lamOf k → Nk k j = 0)
    (hNm : ∀ k (j : G.Idx (lamOf k)), IsMorphG (G.cd.ψ (lamOf k)) (G.cd.ψ (lamOf k)) (Nk k j.1))
    (hN1 : ∀ k, ∃ c ∈ D (lamOf k), ∀ j : G.Idx (lamOf k), Nk k j.1 0 = (c j : Kb))
    (hN2 : ∀ lam, ∀ c ∈ D lam, ∃ a : Fin G'.n → G.E lam, (∀ k, lamOf k ≠ lam → a k = 0) ∧
        ∀ j : G.Idx lam, (c j : Kb) = ∑ k, (a k : Kb) * Nk k j.1 0)
    (hN3 : ∀ lam (a : Fin G'.n → G.E lam), (∀ k, lamOf k ≠ lam → a k = 0) →
        (∀ j : G.Idx lam, ∑ k, (a k : Kb) * Nk k j.1 0 = 0) → a = 0) :
    ∃ (blk' : (Σ lam, Fin (S lam)) → Fin G'.cd.ℓ) (A' : ∀ l, G'.Idx (blk' l) → Einf G' (blk' l)),
      LinearIndependent Ki (fun l => iotaRow G' Ki (A' l)) ∧
      (∀ R : G'.RelSys, (∀ v ∈ R.lieSet (C := Ki), ∀ l, ∑ j, iotaRow G' Ki (A' l) j * v j = 0) →
        R.dim = 0) ∧
      ∀ (l : Σ lam, Fin (S lam)) j, ∑ k, rowLL p w U G' (A' l) k *
        embedL p w (Kst (Kb := Kb) U) (addSkew p w (Nk k j)) = rowLL p w U G (A l.1 l.2) j := by
  classical
  -- differentials of the rows `N_k`, as elements of `E_λ`
  have hmemAll : ∀ lam k (j : G.Idx lam), Nk k j.1 0 ∈ G.E lam := by
    intro lam k j
    by_cases hk : lamOf k = lam
    · subst hk
      obtain ⟨c, -, hcj⟩ := hN1 k
      rw [hcj j]; exact (c j).2
    · rw [hNz k j.1 (by rw [j.2]; exact Ne.symm hk)]; exact zero_mem _
  let dd : ∀ lam, Fin G'.n → G.Idx lam → G.E lam := fun lam k j => ⟨Nk k j.1 0, hmemAll lam k j⟩
  have hc0 : ∀ lam, coeE G (0 : G.E lam) = (0 : Einf G lam) := fun lam => map_zero (coeEHom G lam)
  -- every row space with a row of `A` is nonzero
  have hDl : ∀ lam, 0 < S lam → D lam ≠ ⊥ := by
    intro lam hS hD
    obtain ⟨e, -, he⟩ := hAid lam
    have h := hDA lam ⟨0, hS⟩
    rw [hD] at h
    unfold spanInf at h
    rw [Submodule.bot_coe, Set.image_singleton, Submodule.mem_span_singleton] at h
    obtain ⟨r, hr⟩ := h
    have h0 : (fun i => coeE G ((0 : G.Idx lam → G.E lam) i)) = 0 := by
      funext i; exact map_zero (coeEHom G lam)
    rw [h0, smul_zero] at hr
    have := congrFun hr (e ⟨0, hS⟩)
    rw [he, if_pos rfl] at this
    exact zero_ne_one this
  -- coefficients of the rows of `A` in the basis `dd`
  have hα : ∀ lam (a : Fin (S lam)), ∃ α : Fin G'.n → Einf G lam, (∀ k, lamOf k ≠ lam → α k = 0) ∧
      ∀ j, A lam a j = ∑ k, α k * coeE G (dd lam k j) := by
    intro lam a
    have key : ∀ x ∈ spanInf G (D lam), ∃ α : Fin G'.n → Einf G lam,
        (∀ k, lamOf k ≠ lam → α k = 0) ∧ ∀ j, x j = ∑ k, α k * coeE G (dd lam k j) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨c, hc, rfl⟩ := hx
        obtain ⟨a', ha', hca⟩ := hN2 lam c hc
        refine ⟨fun k => coeE G (a' k), fun k hk => by
          show coeE G (a' k) = 0; rw [ha' k hk]; exact hc0 lam, fun j => ?_⟩
        have hcj : c j = ∑ k, a' k * dd lam k j := Subtype.ext (by
          rw [hca j, IntermediateField.coe_sum]
          rfl)
        show coeEHom G lam (c j) = ∑ k, coeEHom G lam (a' k) * coeEHom G lam (dd lam k j)
        rw [hcj, map_sum]
        simp only [map_mul]
      | zero => exact ⟨0, fun _ _ => rfl, fun j => by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨α, hα0, hαx⟩ := hx
        obtain ⟨β, hβ0, hβy⟩ := hy
        refine ⟨α + β, fun k hk => by simp [hα0 k hk, hβ0 k hk], fun j => ?_⟩
        rw [Pi.add_apply, hαx, hβy, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Pi.add_apply, add_mul]
      | smul r x _ hx =>
        obtain ⟨α, hα0, hαx⟩ := hx
        refine ⟨r • α, fun k hk => by simp [hα0 k hk], fun j => ?_⟩
        rw [Pi.smul_apply, hαx, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
    exact key _ (hDA lam a)
  choose α hα0 hαA using hα
  -- the classes of the rows
  set blk' : (Σ lam, Fin (S lam)) → Fin G'.cd.ℓ := fun l => clsOf l.1 with hblk'
  have hSpos : ∀ l : Σ lam, Fin (S lam), 0 < S l.1 := fun l =>
    lt_of_le_of_lt (Nat.zero_le _) l.2.isLt
  have hψl : ∀ l : Σ lam, Fin (S lam), G'.cd.ψ (blk' l) = G.cd.ψ l.1 := by
    intro l
    obtain ⟨k, hk⟩ := hex l.1 (hDl l.1 (hSpos l))
    show G'.cd.ψ (clsOf l.1) = _
    rw [← hk, ← hcls k, hψ k]
  have hlamk : ∀ (l : Σ lam, Fin (S lam)) (k : Fin G'.n), G'.cd.cls k = blk' l → lamOf k = l.1 :=
    fun l k h => hclsinj k l.1 (hDl l.1 (hSpos l)) h
  have hnotk : ∀ (l : Σ lam, Fin (S lam)) (k : Fin G'.n), lamOf k = l.1 → G'.cd.cls k = blk' l :=
    fun l k h => by rw [hcls k, h]
  choose tr htr using fun l : Σ lam, Fin (S lam) =>
    EinfTransport.einf_transport.{v, w, z} G G' l.1 (blk' l) (hψl l)
  set A' : ∀ l, G'.Idx (blk' l) → Einf G' (blk' l) := fun l k => (tr l).symm (α l.1 l.2 k.1)
    with hA'
  have hα0' : ∀ (l : Σ lam, Fin (S lam)) (k : Fin G'.n), G'.cd.cls k ≠ blk' l → α l.1 l.2 k = 0 :=
    fun l k h => hα0 l.1 l.2 k fun h' => h (hnotk l k h')
  have hiotaRow : ∀ l k, iotaRow G' Ki (A' l) k = iotaE G Ki l.1 (α l.1 l.2 k) := by
    intro l k
    unfold iotaRow
    split_ifs with h
    · have := (htr l).2.2.1 Ki ((tr l).symm (α l.1 l.2 k))
      rw [RingEquiv.apply_symm_apply] at this
      exact this.symm
    · rw [hα0' l k h, IotaHom.iotaE_zero]
  have hrowLL : ∀ l k, rowLL p w U G' (A' l) k = thetaL p w U G (α l.1 l.2 k) := by
    intro l k
    unfold rowLL
    split_ifs with h
    · unfold thetaL
      congr 2
      funext m
      have := (htr l).2.1 ((tr l).symm (α l.1 l.2 k)) m
      rw [RingEquiv.apply_symm_apply] at this
      exact this.symm
    · rw [hα0' l k h, Hnorm.thetaL_zero' G p w U hq hG hmax]
  have hNS0 : embedL p w (Kst (Kb := Kb) U) (addSkew p w (0 : ℕ → Kb)) = 0 := by
    have h1 : addSkew p w (0 : ℕ → Kb) = 0 := by
      unfold addSkew
      rw [show twOfAdd (0 : ℕ → Kb) = 0 from funext fun k => by simp [twOfAdd]]
      exact Indep.skewOf_zero'
    rw [h1]
    unfold embedL
    rw [show (fun n : ℤ => if (w : ℤ) ∣ n then algebraMap Kb (Kst (Kb := Kb) U)
        ((0 : Lk (Kb := Kb) p w).coeff (n / w)) else 0) = 0 from funext fun n => by
      split_ifs <;> simp]
    exact Indep.skewOf_zero'
  -- the identity in `𝕃`
  have hS2 : ∀ (l : Σ lam, Fin (S lam)) j, ∑ k, rowLL p w U G' (A' l) k *
      embedL p w (Kst (Kb := Kb) U) (addSkew p w (Nk k j)) = rowLL p w U G (A l.1 l.2) j := by
    intro l j
    simp only [hrowLL]
    by_cases hj : G.cd.cls j = l.1
    · have hR : rowLL p w U G (A l.1 l.2) j = thetaL p w U G (A l.1 l.2 ⟨j, hj⟩) := by
        unfold rowLL; rw [dif_pos hj]
      rw [hR, hαA, Hnorm.thetaL_sum G p w U hq hG hmax]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Hnorm.thetaL_mul G p w U hq hG hmax]
      by_cases hk : lamOf k = l.1
      · have hjk : G.cd.cls j = lamOf k := hj.trans hk.symm
        have hm := hNm k ⟨j, hjk⟩
        have hdiff : ((dd l.1 k ⟨j, hj⟩ : G.E l.1) : Kb) ∈ endDiffs (G.cd.ψ l.1) := by
          show Nk k j 0 ∈ endDiffs (G.cd.ψ l.1)
          have he : endDiffs (G.cd.ψ (lamOf k)) = endDiffs (G.cd.ψ l.1) := by rw [hk]
          exact he ▸ ⟨_, hm, rfl⟩
        rw [Hnorm.thetaL_coeE_int G p w U hq hG hmax _ hdiff]
        congr 3
        have hsp := Sec5PolarProof.endoOf_spec G l.1 hdiff
        have hm' : IsMorphG (G.cd.ψ l.1) (G.cd.ψ l.1) (Nk k j) := by rw [← hk]; exact hm
        exact (Sec5PolarProof.endo_eq_of_diff' hsp.1 hm' (by rw [hsp.2])).symm
      · rw [hα0 l.1 l.2 k hk, Hnorm.thetaL_zero' G p w U hq hG hmax, zero_mul, zero_mul]
    · have hR : rowLL p w U G (A l.1 l.2) j = 0 := by unfold rowLL; rw [dif_neg hj]
      rw [hR]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : lamOf k = l.1
      · rw [hNz k j (by rw [hk]; exact hj), hNS0, mul_zero]
      · rw [hα0 l.1 l.2 k hk, Hnorm.thetaL_zero' G p w U hq hG hmax, zero_mul]
  -- rows of `A` through `ι`
  have hrowsum : ∀ (l : Σ lam, Fin (S lam)) (j : Fin G.n),
      ∑ k, iotaE G Ki l.1 (α l.1 l.2 k) * algebraMap Kb Ki (Nk k j 0) =
        if h : G.cd.cls j = l.1 then iotaE G Ki l.1 (A l.1 l.2 ⟨j, h⟩) else 0 := by
    intro l j
    split_ifs with hj
    · rw [hαA]
      have := map_sum (IotaHom.iotaHom G (Ki := Ki) l.1)
        (fun k => α l.1 l.2 k * coeE G (dd l.1 k ⟨j, hj⟩)) Finset.univ
      simp only [map_mul] at this
      refine Eq.trans ?_ this.symm
      refine Finset.sum_congr rfl fun k _ => ?_
      show _ = iotaE G Ki l.1 _ * iotaE G Ki l.1 (coeE G _)
      rw [IotaHom.iotaE_coeE]
    · refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : lamOf k = l.1
      · rw [hNz k j (by rw [hk]; exact hj)]; simp
      · rw [hα0 l.1 l.2 k hk, IotaHom.iotaE_zero, zero_mul]
  refine ⟨blk', A', ?_, ?_, hS2⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have hk : ∀ k, ∑ l, g l * iotaE G Ki l.1 (α l.1 l.2 k) = 0 := by
      intro k
      have := congrFun hg k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hiotaRow] at this
      exact this
    intro l0
    obtain ⟨e, -, heA⟩ := hAid l0.1
    set j0 : Fin G.n := (e l0.2).1 with hj0def
    have hj0 : G.cd.cls j0 = l0.1 := (e l0.2).2
    have key : ∑ l, g l * (if h : G.cd.cls j0 = l.1 then iotaE G Ki l.1 (A l.1 l.2 ⟨j0, h⟩)
        else 0) = 0 := by
      have h1 : ∑ k, (∑ l, g l * iotaE G Ki l.1 (α l.1 l.2 k)) * algebraMap Kb Ki (Nk k j0 0) =
          0 := by simp [hk]
      refine Eq.trans ?_ h1
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← hrowsum l j0, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [Fintype.sum_sigma, Finset.sum_eq_single l0.1] at key
    · rw [Finset.sum_eq_single l0.2] at key
      · rw [dif_pos hj0] at key
        have hA1 : A l0.1 l0.2 ⟨j0, hj0⟩ = 1 := by
          have := heA l0.2 l0.2
          rw [if_pos rfl] at this
          exact this
        rw [hA1, IotaHom.iotaE_one, mul_one] at key
        exact key
      · intro a _ ha
        rw [dif_pos hj0]
        have h0 : A l0.1 a ⟨j0, hj0⟩ = 0 := by
          have := heA a l0.2
          rw [if_neg ha] at this
          exact this
        rw [h0, IotaHom.iotaE_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro l' _ hl'
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [dif_neg (fun h => hl' (h.symm.trans hj0)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro R hR
    by_contra hdim
    -- some class has a proper relation space
    obtain ⟨l', hl'⟩ : ∃ l', R.R l' ≠ ⊤ := by
      by_contra hall
      push Not at hall
      apply hdim
      have hbot : R.subspace Kb = ⊥ := by
        rw [eq_bot_iff]
        intro v hv
        rw [Submodule.mem_bot]
        funext k
        have h1 := (Submodule.mem_iInf _).1 hv (G'.cd.cls k)
        have h2 := (Submodule.mem_iInf _).1 h1
          (fun i : G'.Idx (G'.cd.cls k) => if i.1 = k then (1 : G'.E (G'.cd.cls k)) else 0)
        have h3 := (Submodule.mem_iInf _).1 h2 (by rw [hall]; trivial)
        rw [LinearMap.mem_ker] at h3
        simp only [ProdModule.form, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
          LinearMap.proj_apply] at h3
        rw [Finset.sum_eq_single ⟨k, rfl⟩] at h3
        · simpa using h3
        · intro i _ hi
          rw [if_neg (fun h => hi (Subtype.ext h))]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      unfold RelSys.dim
      rw [hbot]
      exact finrank_bot _ _
    obtain ⟨k1, hk1⟩ := G'.cd.cls_surj l'
    set lam := lamOf k1 with hlam
    have hddD : ∀ lam0 k, lamOf k = lam0 → dd lam0 k ∈ D lam0 := by
      intro lam0 k hk
      subst hk
      obtain ⟨c, hc, hcj⟩ := hN1 k
      have : dd (lamOf k) k = c := funext fun j => Subtype.ext (hcj j)
      rw [this]; exact hc
    have hDlam : D lam ≠ ⊥ := by
      intro hbot
      have h0 : ∀ j : G.Idx lam, Nk k1 j.1 0 = 0 := by
        intro j
        have := hddD lam k1 rfl
        rw [hbot, Submodule.mem_bot] at this
        exact congrArg Subtype.val (congrFun this j)
      have := hN3 lam (fun k => if k = k1 then 1 else 0)
        (fun k hk => if_neg (fun (h : k = k1) => hk (by rw [h]))) (fun j => by
          rw [Finset.sum_eq_single k1]
          · simp [h0 j]
          · intro k _ hk; simp [hk]
          · intro h; exact absurd (Finset.mem_univ _) h)
      have := congrFun this k1
      simp at this
    have hclass : ∀ k, G'.cd.cls k = l' ↔ lamOf k = lam := by
      intro k
      constructor
      · intro h; exact hclsinj k lam hDlam (by rw [h, ← hk1, hcls k1])
      · intro h; rw [hcls k, h, ← hcls k1, hk1]
    have hE : G'.E l' = G.E lam := by
      show endField (G'.cd.ψ l') = endField (G.cd.ψ (lamOf k1))
      rw [← hψ k1, hk1]
    obtain ⟨P, hcard, hpiv⟩ := SpecialGeneric.exists_pivots (R.R l')
    choose! cP hcW hc1 hc0 using hpiv
    set τ := IntermediateField.equivOfEq hE with hτ
    set κ : G'.E l' →+* Einf G lam := (coeEHom G lam).comp τ.toRingEquiv.toRingHom with hκ
    set ιE : G'.E l' →+* Ki := (algebraMap Kb Ki).comp (G'.E l').val.toRingHom with hιE
    have hικ : ∀ c, IotaHom.iotaHom G (Ki := Ki) lam (κ c) = ιE c := by
      intro c
      show iotaE G Ki lam (coeE G (τ c)) = algebraMap Kb Ki (c : Kb)
      rw [IotaHom.iotaE_coeE]; rfl
    have hdesc : ∀ a : Fin (S lam), ∀ k : G'.Idx l',
        α lam a k.1 = ∑ p ∈ P, α lam a p.1 * κ (cP p k) := by
      intro a
      refine descent (IotaHom.iotaHom G (Ki := Ki) lam) κ ιE hικ (R.R l') P hcard cP hcW hc1 hc0
        (fun k => α lam a k.1) fun v hv => ?_
      set V : Fin G'.n → Ki := fun k => if h : G'.cd.cls k = l' then v ⟨k, h⟩ else 0 with hVdef
      have hnu : G'.nu V = V := by
        funext i
        show algebraMap Kb Ki (G'.β i) * V i ^ G'.m i = V i
        rw [hβ' i, hG'.1 i, map_one, one_mul, pow_one]
      have hV : V ∈ R.lieSet (C := Ki) := by
        show G'.nu V ∈ R.subspace Ki
        rw [hnu]
        refine (Submodule.mem_iInf _).2 fun lam'' => (Submodule.mem_iInf _).2 fun c =>
          (Submodule.mem_iInf _).2 fun hc => ?_
        rw [LinearMap.mem_ker]
        simp only [ProdModule.form, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
          LinearMap.proj_apply, smul_eq_mul]
        by_cases hl : lam'' = l'
        · subst hl
          refine Eq.trans ?_ (hv c hc)
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [hVdef, dif_pos i.2]
          rfl
        · refine Finset.sum_eq_zero fun i _ => ?_
          simp only [hVdef, dif_neg (fun h => hl (i.2.symm.trans h)), mul_zero]
      have h := hR V hV ⟨lam, a⟩
      simp only [hiotaRow] at h
      rw [← Fintype.sum_subtype_add_sum_subtype (fun j => G'.cd.cls j = l')] at h
      have h2 : ∑ j : {j // ¬ G'.cd.cls j = l'}, iotaE G Ki lam (α lam a j.1) * V j.1 = 0 :=
        Finset.sum_eq_zero fun j _ => by simp only [hVdef, dif_neg j.2, mul_zero]
      rw [h2, add_zero] at h
      refine Eq.trans ?_ h
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hVdef, dif_pos i.2]
      rfl
    -- the basis `dd` of `D lam`, indexed by the coordinates of class `l'`
    let b : G'.Idx l' → D lam := fun k => ⟨dd lam k.1, hddD lam k.1 ((hclass k.1).1 k.2)⟩
    have hbli : LinearIndependent (G.E lam) b := by
      rw [Fintype.linearIndependent_iff]
      intro g hg k
      let a : Fin G'.n → G.E lam := fun k' => if h : G'.cd.cls k' = l' then g ⟨k', h⟩ else 0
      have ha0 : ∀ k', lamOf k' ≠ lam → a k' = 0 := fun k' hk' =>
        dif_neg (fun h => hk' ((hclass k').1 h))
      have hsum : ∀ j : G.Idx lam, ∑ k', (a k' : Kb) * Nk k' j.1 0 = 0 := by
        intro j
        have := congrArg (fun x : D lam => ((x : G.Idx lam → G.E lam) j : Kb)) hg
        simp only [b, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, IntermediateField.coe_sum, IntermediateField.coe_mul, Submodule.coe_zero,
          Pi.zero_apply, IntermediateField.coe_zero] at this
        rw [← Fintype.sum_subtype_add_sum_subtype (fun k' => G'.cd.cls k' = l')]
        have h2 : ∑ k' : {k' // ¬ G'.cd.cls k' = l'}, (a k'.1 : Kb) * Nk k'.1 j.1 0 = 0 :=
          Finset.sum_eq_zero fun k' _ => by simp [a, dif_neg k'.2]
        rw [h2, add_zero, ← this]
        refine Finset.sum_congr rfl fun k' _ => ?_
        simp only [a, dif_pos k'.2]
        rfl
      have := congrFun (hN3 lam a ha0 hsum) k.1
      simpa [a, dif_pos k.2] using this
    have hbspan : Submodule.span (G.E lam) (Set.range b) = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨c, hc⟩ -
      obtain ⟨a, ha0, hca⟩ := hN2 lam c hc
      refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun k => a k.1, ?_⟩
      apply Subtype.ext; funext j; apply Subtype.ext
      simp only [b, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, IntermediateField.coe_sum, IntermediateField.coe_mul]
      rw [hca j, ← Fintype.sum_subtype_add_sum_subtype (fun k' => G'.cd.cls k' = l')]
      have h2 : ∑ k' : {k' // ¬ G'.cd.cls k' = l'}, (a k'.1 : Kb) * Nk k'.1 j.1 0 = 0 :=
        Finset.sum_eq_zero fun k' _ => by
          rw [ha0 k'.1 (fun h => k'.2 ((hclass k'.1).2 h))]; simp
      rw [h2, add_zero]
    have hfinD : Module.finrank (G.E lam) (D lam) = Fintype.card (G'.Idx l') := by
      rw [← finrank_span_eq_card hbli, hbspan, finrank_top]
    have hPlt : P.card < Fintype.card (G'.Idx l') := by
      rw [hcard]
      have := Submodule.finrank_lt (s := R.R l') hl'
      rwa [Module.finrank_fintype_fun_eq_card] at this
    -- the smaller row space
    let Φ : (G'.Idx l' → G.E lam) → (G.Idx lam → G.E lam) := fun t => ∑ k, t k • dd lam k.1
    let ct : P → (G'.Idx l' → G.E lam) := fun p k => τ (cP p.1 k)
    let D' : Submodule (G.E lam) (G.Idx lam → G.E lam) :=
      Submodule.span (G.E lam) (Set.range fun p => Φ (ct p))
    have hD'le : D' ≤ D lam := Submodule.span_le.2 (by
      rintro _ ⟨p, rfl⟩
      exact Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ (hddD lam k.1 ((hclass k.1).1 k.2)))
    have hD'J : JSupp G qQ lam D' := fun c hc => hDJ lam c (hD'le hc)
    have hD'A : ∀ a, A lam a ∈ spanInf G D' := by
      intro a
      have hrep : A lam a = ∑ p : P, α lam a p.1.1 • (fun j => coeE G (Φ (ct p) j)) := by
        funext j
        rw [hαA, ← Fintype.sum_subtype_add_sum_subtype (fun k' => G'.cd.cls k' = l')]
        have h2 : ∑ k' : {k' // ¬ G'.cd.cls k' = l'}, α lam a k'.1 * coeE G (dd lam k'.1 j) = 0 :=
          Finset.sum_eq_zero fun k' _ => by
            rw [hα0 lam a k'.1 (fun h => k'.2 ((hclass k'.1).2 h)), zero_mul]
        rw [h2, add_zero]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hΦ : ∀ p : P, coeE G (Φ (ct p) j) = ∑ k : G'.Idx l', κ (cP p.1 k) * coeE G (dd lam k.1 j) := by
          intro p
          show coeEHom G lam ((∑ k : G'.Idx l', ct p k • dd lam k.1) j) = _
          rw [Finset.sum_apply, map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          show coeEHom G lam (ct p k * dd lam k.1 j) = _
          rw [map_mul]
          rfl
        simp only [hΦ]
        calc ∑ k : G'.Idx l', α lam a k.1 * coeE G (dd lam k.1 j)
            = ∑ k : G'.Idx l', (∑ p ∈ P, α lam a p.1 * κ (cP p k)) * coeE G (dd lam k.1 j) :=
              Finset.sum_congr rfl fun k _ => by rw [← hdesc a k]
          _ = ∑ p ∈ P, α lam a p.1 * ∑ k : G'.Idx l', κ (cP p k) * coeE G (dd lam k.1 j) := by
              simp only [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => by ring
          _ = _ := (Finset.sum_coe_sort P _).symm
      rw [hrep]
      exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨Φ (ct p), Submodule.subset_span ⟨p, rfl⟩, rfl⟩)
    have hfinD' : Module.finrank (G.E lam) D' ≤ P.card := by
      have := finrank_range_le_card (R := G.E lam) (fun p : P => Φ (ct p))
      rw [Fintype.card_coe] at this
      exact this
    have := hDmin lam D' hD'J hD'A
    omega

end

end ZilberPinkCurves.QuotCoreRows
