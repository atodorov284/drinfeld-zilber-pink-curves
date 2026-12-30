module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkCurves.Infra.Stmts
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.SpecialClosure
public import DrinfeldZilberPinkLowDim.Proofs.PointClosure
public import DrinfeldZilberPinkCurves.Infra.QuotCurve
public import DrinfeldZilberPinkCurves.Infra.QuotHeight
public import DrinfeldZilberPinkCurves.Infra.QuotLine
public import DrinfeldZilberPinkCurves.Infra.QuotUltra
public import DrinfeldZilberPinkCurves.Infra.QuotCoreQ
public import DrinfeldZilberPinkCurves.Infra.QuotCoreRows

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false

/-!
# `lem:quotient` (Lemma 7.3): the quotient curve

Leaf D-QUOT of `goals/zp-curves/LEAVES.md`. Manuscript: release v0.1.0, Lemma 7.3 and its proof
(`main.tex`, l. 379-389), with the fibre bound of the proof of Theorem 7.1 (l. 420).

Statement-first split. The parent `quotient_of_deps` (the type `QuotientStmt`, with the dependency
`NfrelStmt` for `s ≥ 2`) is assembled from:

* `sum_S_ge_two` : `s = ∑_λ s_λ ≥ 2` (Lemma 3.4 + [LD, Lemma 3.1(e)]);
* `hgt_uPt_conj_lt_top` : `𝔥` of the coordinates of `[σ x]` is finite (`ĥ(σ_i x_i) = M_i`);
* `quot_alg` : the algebraic core: `L`, `π = f_{N_π}`, `A'` with `A_∞ = A' N_π`, rank, the
  kernel of `ι(A')`, the kernel of `π`, preimages of special subgroups, and the transfer
  `A_∞[y] = u ⇒ A'[π y] = u` in `\widehat{𝓜}`;
* `quot_curve` : `C' = closure π(C_0)` is an irreducible curve and `π|_C` has bounded fibres;
* `quot_J` : `J_{C'} = J'`;
* `quot_no_line` : the sequence `z_i = π(x_i)` lies in no coset of a one-dimensional connected
  algebraic subgroup (the `𝒟`-line argument, l. 386);
* `quot_diff_stab` : hence `D_{C'}` is a surface and `Stab(C')` is finite.
-/

universe u v w z

namespace ZilberPinkCurves.Quotient

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5 ZilberPinkLowDim.Sec9Draft Filter
open scoped ENNReal Topology

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

section Parts

variable (G : ProdModule Fq Kb)

/-- **`s ≥ 2`** (manuscript l. 367: "Then `s ≥ 2` by Lemma 3.4"). Route: `x 0` is optimal, so
`specialDim {x 0} + 2 ≤ n` by `lem:nfrel`; `specialDim {x} + sTot x = n` by [LD, Lemma 3.1(e)]
(`PointClosureProof.normalized_point_closure_proof`); `sTot (x 0) = ∑ S` by `hbd.split`. -/
theorem sum_S_ge_two (hnfrel : NfrelStmt Fq Kb) (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq)
    (qQ : Fin G.n → Bool) (γ : Fin G.n → Kb) (Cv : Set (Fin G.n → Kb))
    (K : IntermediateField (RatFunc Fq) Kb) (U : Ultrafilter ℕ) (M : ℕ → ℝ)
    (x : ℕ → Fin G.n → Kb) (S : Fin G.cd.ℓ → ℕ) (hbd : BDSetting G qQ γ Cv K U M x S) :
    2 ≤ ∑ lam, S lam := by
  have h1 := ((hnfrel G hP hT qQ γ Cv hbd.nf).1 (x 0) (hbd.opt 0)).1
  have h2 := (PointClosureProof.normalized_point_closure_proof G hP hT hbd.nf.1 hbd.nf.2.1
    (x 0)).2.1
  have h3 : sTot G Kb (x 0) = ∑ lam, S lam := Finset.sum_congr rfl fun lam _ => hbd.split 0 lam
  omega

/-- **Heights of conjugates** (manuscript l. 367 and l. 377: "`h(y_i)/M_i` is bounded" and "the
heights are invariant under `σ_i`"). Every coordinate of `σ_i x_i` has Weil height at most
`ĥ(x_i) + c = M_i + c` (Weil and canonical heights differ by a bounded amount, [LD, Section 2.5]),
and `σ_i` preserves `ĥ`; so `𝔥 ≤ 1 < ⊤`. -/
theorem hgt_uPt_conj_lt_top (qQ : Fin G.n → Bool) (γ : Fin G.n → Kb) (Cv : Set (Fin G.n → Kb))
    (K : IntermediateField (RatFunc Fq) Kb) (U : Ultrafilter ℕ) (M : ℕ → ℝ)
    (x : ℕ → Fin G.n → Kb) (S : Fin G.cd.ℓ → ℕ) (hbd : BDSetting G qQ γ Cv K U M x S)
    (σ : ℕ → (Kb ≃ₐ[K] Kb)) (j : Fin G.n) :
    hgt (Fq := Fq) U M (uPt U G (fun i => fun k => σ i (x i k)) j) < ⊤ :=
  QuotHeight.hgt_uPt_conj_lt_top G qQ γ Cv K U M x S hbd σ j

variable (p : ℕ) [Fact p.Prime] [CharP Kb p] [PerfectRing Kb p] (w : ℕ)

/-- **(K1) The minimal row space** (l. 383: "the rows of `N_π` form an `E`-basis of the annihilator
of `Lie L`"). For each block, a `J`-supported `E_λ`-subspace `D_λ` of rows whose
`E_{λ,∞}`-span contains the rows of `A_∞`, of minimal dimension. Minimality replaces "largest
special subgroup `L`" (and avoids intersecting `E`-rational subspaces). -/
theorem core_rowspace (qQ : Fin G.n → Bool) (S : Fin G.cd.ℓ → ℕ)
    (A : ∀ lam, Fin (S lam) → G.Idx lam → Einf G lam) (hAJ : ∀ lam a, IsJRow G qQ (A lam a))
    (lam : Fin G.cd.ℓ) :
    ∃ D : Submodule (G.E lam) (G.Idx lam → G.E lam), QuotCoreQ.JSupp G qQ lam D ∧
      (∀ a, A lam a ∈ spanInf G D) ∧
      ∀ D' : Submodule (G.E lam) (G.Idx lam → G.E lam), QuotCoreQ.JSupp G qQ lam D' →
        (∀ a, A lam a ∈ spanInf G D') → Module.finrank (G.E lam) D ≤ Module.finrank (G.E lam) D' := by
  classical
  let J0 : Submodule (G.E lam) (G.Idx lam → G.E lam) :=
    { carrier := {c | ∀ j : G.Idx lam, qQ j.1 = true → c j = 0}
      add_mem' := fun ha hb j hj => by simp [ha j hj, hb j hj]
      zero_mem' := fun j _ => rfl
      smul_mem' := fun r c hc j hj => by simp [hc j hj] }
  have hc0 : coeE G (0 : G.E lam) = 0 := map_zero (coeEHom G lam)
  have hc1 : coeE G (1 : G.E lam) = 1 := map_one (coeEHom G lam)
  have hJ0 : ∀ a, A lam a ∈ spanInf G J0 := by
    intro a
    have hb : A lam a = ∑ j, A lam a j • Pi.single j (1 : Einf G lam) := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [hb]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hj : qQ j.1 = true
    · rw [hAJ lam a j hj, zero_smul]; exact zero_mem _
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single j 1, ?_, ?_⟩)
      · intro i hi
        rw [Pi.single_apply, if_neg]
        rintro rfl; exact hj hi
      · funext i
        by_cases hij : i = j
        · subst hij; simp [hc1]
        · simp [Pi.single_apply, hij, hc0]
  have hex : ∃ n, ∃ D : Submodule (G.E lam) (G.Idx lam → G.E lam), QuotCoreQ.JSupp G qQ lam D ∧
      (∀ a, A lam a ∈ spanInf G D) ∧ Module.finrank (G.E lam) D = n :=
    ⟨_, J0, fun c hc => hc, hJ0, rfl⟩
  obtain ⟨D, hDJ, hDA, hDn⟩ := Nat.find_spec hex
  refine ⟨D, hDJ, hDA, fun D' hD'J hD'A => ?_⟩
  rw [hDn]
  exact Nat.find_min' hex ⟨D', hD'J, hD'A, rfl⟩

/-- **(K2) The quotient map attached to row spaces** (l. 381, [LD, Prop. 3.2]). Route: put
`RL_λ = β⁻¹ D_λ` (`β_j = dQ_j ∈ E_λ`), take the pivot rows `N` of `QuotientProof.exists_pivot_package`
and `G' = quotModule G s`, `π = (rowPoly N_q)_q` (copy of `normalized_quotient_map_max`); the
pivot rows have differentials in `D_λ`, form a basis of it, vanish on `G_Q` (`D` is `J`-supported,
an endomorphism with differential `0` is `0`), have coefficients in `K` (good field); `coordJ ⊄ H_RL`
since some `D_λ ≠ 0`; preimages: a component of `π⁻¹(c + H'')` is a coset of a special subgroup
containing `H_RL ⊇ coordQ`, so if it contained `coordJ` it would be everything and `H'' = π(G) = G'`
([LD, Lemma 3.1(d)]). -/
theorem core_quotient (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hG : IsNormalized G) (hmax : HasMaxOrders G) (qQ : Fin G.n → Bool)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (D : ∀ lam, Submodule (G.E lam) (G.Idx lam → G.E lam)) (hDJ : ∀ lam, QuotCoreQ.JSupp G qQ lam (D lam))
    (hD0 : ∃ lam, D lam ≠ ⊥) :
    ∃ (G' : ProdModule Fq Kb) (π : Fin G'.n → MvPolynomial (Fin G.n) Kb) (RL : G.RelSys)
      (T : Set (Fin G.n → Kb)) (lamOf : Fin G'.n → Fin G.cd.ℓ) (clsOf : Fin G.cd.ℓ → Fin G'.cd.ℓ)
      (Nk : Fin G'.n → Fin G.n → ℕ → Kb) (Dd : ℕ),
      IsNormalized G' ∧ HasMaxOrders G' ∧ (∀ k, G'.β k = 1) ∧ IsALinear G G' Kb π ∧
      (∀ k m, (π k).coeff m ∈ K) ∧
      (∀ y y' : Fin G.n → Kb, (∀ i, qQ i = false → y i = y' i) →
        polyMap π Kb y = polyMap π Kb y') ∧
      T.Finite ∧ {y | polyMap π Kb y = 0} = ⋃ t ∈ T, transl t (RL.specialSet Kb) ∧
      ¬ coordJ G qQ ⊆ RL.specialSet Kb ∧
      (∀ (R'' : G'.RelSys) (c : Fin G'.n → Kb) (B : Set (Fin G.n → Kb)), IsIrred B →
        B ⊆ polyMap π Kb ⁻¹' transl c (R''.specialSet Kb) → R''.specialSet Kb ≠ Set.univ →
        ∃ (x₀ : Fin G.n → Kb) (R' : G.RelSys), B ⊆ transl x₀ (R'.specialSet Kb) ∧
          ¬ coordJ G qQ ⊆ R'.specialSet Kb) ∧
      (∀ k, G'.cd.cls k = clsOf (lamOf k)) ∧ (∀ k, G'.cd.ψ (G'.cd.cls k) = G.cd.ψ (lamOf k)) ∧
      (∀ lam, D lam ≠ ⊥ → ∃ k, lamOf k = lam) ∧
      (∀ k lam, D lam ≠ ⊥ → G'.cd.cls k = clsOf lam → lamOf k = lam) ∧
      (∀ k j e, Dd < e → Nk k j e = 0) ∧
      (∀ y k, polyMap π Kb y k = ∑ j, evalAdd (Fintype.card Fq) (Nk k j) (y j)) ∧
      (∀ k j, G.cd.cls j ≠ lamOf k → Nk k j = 0) ∧
      (∀ k (j : G.Idx (lamOf k)), IsMorphG (G.cd.ψ (lamOf k)) (G.cd.ψ (lamOf k)) (Nk k j.1)) ∧
      (∀ k, ∃ c ∈ D (lamOf k), ∀ j : G.Idx (lamOf k), Nk k j.1 0 = (c j : Kb)) ∧
      (∀ lam, ∀ c ∈ D lam, ∃ a : Fin G'.n → G.E lam, (∀ k, lamOf k ≠ lam → a k = 0) ∧
        ∀ j : G.Idx lam, (c j : Kb) = ∑ k, (a k : Kb) * Nk k j.1 0) ∧
      (∀ lam (a : Fin G'.n → G.E lam), (∀ k, lamOf k ≠ lam → a k = 0) →
        (∀ j : G.Idx lam, ∑ k, (a k : Kb) * Nk k j.1 0 = 0) → a = 0) :=
  QuotCoreQ.core_quotient_proof G hP hT hG hmax qQ K hK D hDJ hD0

/-- **(K3) The rows `A'`** (l. 383: "the rows of `A_∞` lie in its span over the `E_{λ,∞}`, which
gives `A'`", rank, kernel of `ι(A')`). Route: write `A_{λ a} = ∑_k a_k diff(N_k)` over `E_{λ,∞}`
(the `diff(N_k)` with `lamOf k = λ` are an `E_λ`-basis of `D_λ`, and `A_{λ a} ∈ spanInf D_λ`) and
transport the coefficients to `Einf G' (clsOf λ)` (`EinfTransport.einf_transport`); `Θ` is a ring map
with `Θ(coeE c) = ψ_c` for integral `c` (`Hnorm.thetaL_mul`, `thetaL_coeE_int`), giving the identity
in `𝕃`. Rank: `ι(A) = ι(A') ι(diff N)` and the identity minor of `A`. Kernel: if `Lie H_{R''} ⊆
ker ι(A')` with `R''.dim > 0`, then `ι(A'_l) ∈ span_{C_∞} R''` descends to `span_{E_∞} R''`
(reduced echelon form over `E`), so `D' = {∑_k a_k diff(N_k) : a ∈ R''}` is `J`-supported, contains
the rows of `A` in its `E_∞`-span and has smaller dimension than `D`, against minimality. -/
theorem core_rows {Ki : Type z} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
    [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]
    (hq : Fintype.card Fq = p ^ w) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (qQ : Fin G.n → Bool) (U : Ultrafilter ℕ) (S : Fin G.cd.ℓ → ℕ)
    (A : ∀ lam, Fin (S lam) → G.Idx lam → Einf G lam)
    (hAid : ∀ lam, ∃ e : Fin (S lam) ↪ G.Idx lam, (∀ b, qQ (e b).1 = false) ∧
        ∀ a b, A lam a (e b) = if a = b then 1 else 0)
    (D : ∀ lam, Submodule (G.E lam) (G.Idx lam → G.E lam)) (hDJ : ∀ lam, QuotCoreQ.JSupp G qQ lam (D lam))
    (hDA : ∀ lam a, A lam a ∈ spanInf G (D lam))
    (hDmin : ∀ lam (D' : Submodule (G.E lam) (G.Idx lam → G.E lam)), QuotCoreQ.JSupp G qQ lam D' →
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
        embedL p w (Kst (Kb := Kb) U) (addSkew p w (Nk k j)) = rowLL p w U G (A l.1 l.2) j :=
  QuotCoreRows.core_rows_proof G p w hq hG hmax qQ U S A hAid D hDJ hDA hDmin G' hG' hmax' hβ' lamOf
    clsOf Nk hcls hψ hex hclsinj hNz hNm hN1 hN2 hN3

/-- Some row space is nonzero: `A_∞` has an identity minor and `s ≥ 1`. -/
theorem core_ne_bot (qQ : Fin G.n → Bool) (S : Fin G.cd.ℓ → ℕ) (hs : 1 ≤ ∑ lam, S lam)
    (A : ∀ lam, Fin (S lam) → G.Idx lam → Einf G lam)
    (hAid : ∀ lam, ∃ e : Fin (S lam) ↪ G.Idx lam, (∀ b, qQ (e b).1 = false) ∧
        ∀ a b, A lam a (e b) = if a = b then 1 else 0)
    (D : ∀ lam, Submodule (G.E lam) (G.Idx lam → G.E lam))
    (hDA : ∀ lam a, A lam a ∈ spanInf G (D lam)) : ∃ lam, D lam ≠ ⊥ := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨lam, -, hlam⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := S)
    (by omega)
  obtain ⟨e, -, he⟩ := hAid lam
  have a : Fin (S lam) := ⟨0, Nat.pos_of_ne_zero hlam⟩
  have h := hDA lam a
  rw [hcon lam] at h
  have hz : A lam a = 0 := by
    unfold spanInf at h
    rw [Submodule.bot_coe, Set.image_singleton, Submodule.mem_span_singleton] at h
    obtain ⟨r, hr⟩ := h
    rw [← hr]
    have h0 : (fun i => coeE G ((0 : G.Idx lam → G.E lam) i)) = 0 := by
      funext i; exact map_zero (coeEHom G lam)
    rw [h0, smul_zero]
  have := congrFun hz (e a)
  rw [he a a, if_pos rfl] at this
  exact one_ne_zero this

/-- **The algebraic core of `lem:quotient`**, with the quotient map given by rows of endomorphisms
`N_{k j}` (`π_k(y) = ∑_j ψ_{N_{k j}}(y_j)`) and the identity `A_∞ = A' N_π` read in `𝕃`
(`∑_k Θ(A'_{l k}) ψ(N_{k j}) = Θ(A_{l j})`). (l. 383, first paragraph of the proof). Route: `L` is
the largest special subgroup of `G_J` with `Lie L ⊆ ker ι(A_∞)` (sums of special subgroups are
special, [LD, Thm 2.1]); `L ≠ G_J` since `A_∞` has an identity minor and `s ≥ 1`. `π = f_{N_π}`
with `(ker π)^0 = L × G_Q` (`Infra.QuotientMap.normalized_quotient_map_max` applied to `L × G_Q`,
which is the quotient module `quotModule` with the blocks of `G`, so `Einf G' (blk' l)` is
`Einf G l.1` by definition); the rows of `N_π` are an `E`-basis of the annihilator of `Lie L`, the
rows of `A_∞` lie in its `E_{λ,∞}`-span, giving `A'`. Rank: `ι(A_∞) = ι(A') ι(N_π)`. Kernel of
`ι(A')`: an `E`-rational subspace there pulls back to one in `ker ι(A_∞)` strictly containing
`Lie L`. Preimages: a component of `π^{-1}(c + H'')` is a coset of a special subgroup containing
`L × G_Q`, which contains `G_J` only if `H'' = J'` ([LD, Lemma 3.1(d)]). Transfer:
`[π y] = ψ(N_π)[y]` exactly in `𝒦`, and `Θ(A') ψ(N_π) = Θ(A_∞)` (`Θ` is a ring map extending
`c ↦ ψ_c`), so the partial sums differ by finitely many terms of order `≈ -N`, whose `𝔥` is
`O(p^{-N})` times `𝔥` of the coordinates of `[y]`. -/
theorem quot_core {Ki : Type z} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
    [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]
    (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hq : Fintype.card Fq = p ^ w)
    (hG : IsNormalized G) (hmax : HasMaxOrders G) (qQ : Fin G.n → Bool)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (U : Ultrafilter ℕ) (M : ℕ → ℝ) (hU : UltraSetting U M) (S : Fin G.cd.ℓ → ℕ)
    (hs : 1 ≤ ∑ lam, S lam)
    (A : ∀ lam, Fin (S lam) → G.Idx lam → Einf G lam)
    (hAJ : ∀ lam a, IsJRow G qQ (A lam a))
    (hAid : ∀ lam, ∃ e : Fin (S lam) ↪ G.Idx lam, (∀ b, qQ (e b).1 = false) ∧
        ∀ a b, A lam a (e b) = if a = b then 1 else 0) :
    ∃ (G' : ProdModule Fq Kb) (π : Fin G'.n → MvPolynomial (Fin G.n) Kb)
      (blk' : (Σ lam, Fin (S lam)) → Fin G'.cd.ℓ) (A' : ∀ l, G'.Idx (blk' l) → Einf G' (blk' l))
      (RL : G.RelSys) (T : Set (Fin G.n → Kb)),
      IsNormalized G' ∧ HasMaxOrders G' ∧ IsALinear G G' Kb π ∧
      (∀ k m, (π k).coeff m ∈ K) ∧
      (∀ y y' : Fin G.n → Kb, (∀ i, qQ i = false → y i = y' i) →
        polyMap π Kb y = polyMap π Kb y') ∧
      LinearIndependent Ki (fun l => iotaRow G' Ki (A' l)) ∧
      (∀ R : G'.RelSys, (∀ v ∈ R.lieSet (C := Ki), ∀ l, ∑ j, iotaRow G' Ki (A' l) j * v j = 0) →
        R.dim = 0) ∧
      T.Finite ∧ {y | polyMap π Kb y = 0} = ⋃ t ∈ T, transl t (RL.specialSet Kb) ∧
      ¬ coordJ G qQ ⊆ RL.specialSet Kb ∧
      (∀ (R'' : G'.RelSys) (c : Fin G'.n → Kb) (B : Set (Fin G.n → Kb)), IsIrred B →
        B ⊆ polyMap π Kb ⁻¹' transl c (R''.specialSet Kb) → R''.specialSet Kb ≠ Set.univ →
        ∃ (x₀ : Fin G.n → Kb) (R' : G.RelSys), B ⊆ transl x₀ (R'.specialSet Kb) ∧
          ¬ coordJ G qQ ⊆ R'.specialSet Kb) ∧
      ∃ (Nk : Fin G'.n → Fin G.n → ℕ → Kb) (D : ℕ), (∀ k j e, D < e → Nk k j e = 0) ∧
        (∀ y k, polyMap π Kb y k = ∑ j, evalAdd (Fintype.card Fq) (Nk k j) (y j)) ∧
        ∀ (l : Σ lam, Fin (S lam)) j, ∑ k, rowLL p w U G' (A' l) k *
          embedL p w (Kst (Kb := Kb) U) (addSkew p w (Nk k j)) = rowLL p w U G (A l.1 l.2) j := by
  classical
  choose D hDJ hDA hDmin using core_rowspace G qQ S A hAJ
  have hD0 := core_ne_bot G qQ S hs A hAid D hDA
  obtain ⟨G', π, RL, T, lamOf, clsOf, Nk, Dd, hG', hmax', hβ', hπ, hπK, hπJ, hTf, hker, hJL, hpre,
    hcls, hψ, hex, hinj, hNd, hπN, hNz, hNm, hN1, hN2, hN3⟩ := core_quotient G hP hT hG hmax qQ K hK D hDJ hD0
  obtain ⟨blk', A', hlin, hkerA, hSr⟩ := core_rows (Ki := Ki) G p w hq hG hmax qQ U S A hAid D hDJ
    hDA hDmin G' hG' hmax' hβ' lamOf clsOf Nk hcls hψ hex hinj hNz hNm hN1 hN2 hN3
  exact ⟨G', π, blk', A', RL, T, hG', hmax', hπ, hπK, hπJ, hlin, hkerA, hTf, hker, hJL, hpre, Nk, Dd,
    hNd, hπN, hSr⟩

/-- **The algebraic core with the ultrapower transfer** (l. 383). From `quot_core` and
`Infra/QuotUltra.lean`. -/
theorem quot_alg {Ki : Type z} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
    [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]
    (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hq : Fintype.card Fq = p ^ w)
    (hG : IsNormalized G) (hmax : HasMaxOrders G) (qQ : Fin G.n → Bool)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (U : Ultrafilter ℕ) (M : ℕ → ℝ) (hU : UltraSetting U M) (S : Fin G.cd.ℓ → ℕ)
    (hs : 1 ≤ ∑ lam, S lam)
    (A : ∀ lam, Fin (S lam) → G.Idx lam → Einf G lam)
    (hAJ : ∀ lam a, IsJRow G qQ (A lam a))
    (hAid : ∀ lam, ∃ e : Fin (S lam) ↪ G.Idx lam, (∀ b, qQ (e b).1 = false) ∧
        ∀ a b, A lam a (e b) = if a = b then 1 else 0) :
    ∃ (G' : ProdModule Fq Kb) (π : Fin G'.n → MvPolynomial (Fin G.n) Kb)
      (blk' : (Σ lam, Fin (S lam)) → Fin G'.cd.ℓ) (A' : ∀ l, G'.Idx (blk' l) → Einf G' (blk' l))
      (RL : G.RelSys) (T : Set (Fin G.n → Kb)),
      IsNormalized G' ∧ HasMaxOrders G' ∧ IsALinear G G' Kb π ∧
      (∀ k m, (π k).coeff m ∈ K) ∧
      (∀ y y' : Fin G.n → Kb, (∀ i, qQ i = false → y i = y' i) →
        polyMap π Kb y = polyMap π Kb y') ∧
      LinearIndependent Ki (fun l => iotaRow G' Ki (A' l)) ∧
      (∀ R : G'.RelSys, (∀ v ∈ R.lieSet (C := Ki), ∀ l, ∑ j, iotaRow G' Ki (A' l) j * v j = 0) →
        R.dim = 0) ∧
      T.Finite ∧ {y | polyMap π Kb y = 0} = ⋃ t ∈ T, transl t (RL.specialSet Kb) ∧
      ¬ coordJ G qQ ⊆ RL.specialSet Kb ∧
      (∀ (R'' : G'.RelSys) (c : Fin G'.n → Kb) (B : Set (Fin G.n → Kb)), IsIrred B →
        B ⊆ polyMap π Kb ⁻¹' transl c (R''.specialSet Kb) → R''.specialSet Kb ≠ Set.univ →
        ∃ (x₀ : Fin G.n → Kb) (R' : G.RelSys), B ⊆ transl x₀ (R'.specialSet Kb) ∧
          ¬ coordJ G qQ ⊆ R'.specialSet Kb) ∧
      (∀ y : ℕ → Fin G.n → Kb, (∀ j, hgt (Fq := Fq) U M (uPt U G y j) < ⊤) →
        ∀ k, hgt (Fq := Fq) U M (uPt U G' (fun i => polyMap π Kb (y i)) k) < ⊤) ∧
      (∀ (y : ℕ → Fin G.n → Kb) (v : ℕ → Kb), (∀ j, hgt (Fq := Fq) U M (uPt U G y j) < ⊤) →
        ∀ l : Σ lam, Fin (S lam), RowEqU p w U M G (A l.1 l.2) y v →
          RowEqU p w U M G' (A' l) (fun i => polyMap π Kb (y i)) v) := by
  obtain ⟨G', π, blk', A', RL, T, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, Nk, D, hNk, hπ,
    hSr⟩ := quot_core (Ki := Ki) G p w hP hT hq hG hmax qQ K hK U M hU S hs A hAJ hAid
  refine ⟨G', π, blk', A', RL, T, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    fun y hy k => QuotUltra.hgt_polyMap_lt_top p w U M G G' hq hU π Nk D hNk hπ y hy k,
    fun y v hy l h => QuotUltra.rowEqU_transfer p w U M G G' hq hU π Nk D hNk hπ _ _ (hSr l) y hy
      v h⟩

end Parts

section Geometry

variable (G : ProdModule Fq Kb)

/-- **`C'` is an irreducible curve, and `π|_C` has bounded fibres** (l. 383 "If `C'` were a point,
`C_0` would lie in a coset of `L`", and l. 420). Route: `C'` is the closure of the image of an
irreducible set, of dimension `≤ 1`. If it were a point, `C` would lie in the finite union
`π^{-1}(z)` of cosets of `H_L`, hence in one (irreducible), so `G_J = J_C ⊆ H_L`. Fibres: each
`C ∩ (a + H_L)` is a proper closed subset of the irreducible curve `C`, hence finite, and of
cardinality `≤ deg C · deg H_L` (Bezout, `Infra/GenDegBezout.lean`), uniformly in `a`. -/
theorem quot_curve (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (G' : ProdModule Fq Kb)
    (qQ : Fin G.n → Bool) (γ : Fin G.n → Kb) (Cv : Set (Fin G.n → Kb))
    (hnf : IsNormalFormCurve G qQ γ Cv) (π : Fin G'.n → MvPolynomial (Fin G.n) Kb)
    (hπ : IsALinear G G' Kb π) (RL : G.RelSys) (T : Set (Fin G.n → Kb)) (hT' : T.Finite)
    (hker : {y | polyMap π Kb y = 0} = ⋃ t ∈ T, transl t (RL.specialSet Kb))
    (hJL : ¬ coordJ G qQ ⊆ RL.specialSet Kb) :
    IsIrred (zarCl (polyMap π Kb '' Cv)) ∧ varDim (zarCl (polyMap π Kb '' Cv)) = 1 ∧
      ∃ b : ℕ, ∀ z, (Cv ∩ polyMap π Kb ⁻¹' {z}).Finite ∧ (Cv ∩ polyMap π Kb ⁻¹' {z}).ncard ≤ b := by
  obtain ⟨-, -, hirr, hd, -, -, hJ, -⟩ := hnf
  have hno : ∀ a, ¬ Cv ⊆ transl a (RL.specialSet Kb) := by
    intro a hsub
    obtain ⟨Rc, hRc, -⟩ := SpecialGeneric.special_closure_aux Kb Cv hirr
    have hRcJ := hJ Rc hRc
    obtain ⟨⟨x₁, hx₁, -⟩, hmin⟩ := hRc
    exact hJL (hRcJ ▸ hmin RL ⟨x₁, hx₁, SpecialGeneric.subset_transl_of_mem Kb RL hsub hx₁⟩)
  exact QuotCurve.curve_and_fibres hirr hd π hπ.1 _ ⟨_, rfl⟩ T hT' hker hno

/-- **`J_{C'} = J'`** (l. 383: "If `C' ⊆ c + J''` with `J''` special, then `C_0` lies in a
component of `π^{-1}(c + J'')` … so `J' ⊆ J''`"). -/
theorem quot_J (G' : ProdModule Fq Kb) (qQ : Fin G.n → Bool) (γ : Fin G.n → Kb)
    (Cv : Set (Fin G.n → Kb)) (hnf : IsNormalFormCurve G qQ γ Cv)
    (π : Fin G'.n → MvPolynomial (Fin G.n) Kb)
    (hpre : ∀ (R'' : G'.RelSys) (c : Fin G'.n → Kb) (B : Set (Fin G.n → Kb)), IsIrred B →
        B ⊆ polyMap π Kb ⁻¹' transl c (R''.specialSet Kb) → R''.specialSet Kb ≠ Set.univ →
        ∃ (x₀ : Fin G.n → Kb) (R' : G.RelSys), B ⊆ transl x₀ (R'.specialSet Kb) ∧
          ¬ coordJ G qQ ⊆ R'.specialSet Kb) :
    ∀ R : G'.RelSys, R.IsClosureOf Kb (zarCl (polyMap π Kb '' Cv)) → R.specialSet Kb = Set.univ := by
  intro R hR
  by_contra hne
  obtain ⟨-, -, hirr, -, -, -, hJ, -⟩ := hnf
  obtain ⟨⟨c, -, hc⟩, -⟩ := hR
  have hCv : Cv ⊆ polyMap π Kb ⁻¹' transl c (R.specialSet Kb) := fun y hy =>
    hc (MvPolynomial.zeroLocus_vanishingIdeal_le _ ⟨y, hy, rfl⟩)
  obtain ⟨x₀, R', hsub, hnot⟩ := hpre R c Cv hirr hCv hne
  obtain ⟨Rc, hRc, -⟩ := SpecialGeneric.special_closure_aux Kb Cv hirr
  have hRcJ := hJ Rc hRc
  obtain ⟨⟨x₁, hx₁, -⟩, hmin⟩ := hRc
  exact hnot (hRcJ ▸ hmin R' ⟨x₁, hx₁, SpecialGeneric.subset_transl_of_mem Kb R' hsub hx₁⟩)

/-- **`C'` is neither a translate of a one-dimensional algebraic group nor has an infinite
stabilizer** (l. 386, last two sentences). Route: `D = D_{C'}` is irreducible of dimension `≤ 2`
and contains the curves `C' - c`. If `dim D ≤ 1`, then `D = C' - c` for all `c ∈ C'`, so all
differences of points of `C'` stabilize `C'`, `D ⊆ Stab(C')` (closed) `⊆ C' - c = D`, and `D` is a
one-dimensional connected algebraic subgroup with `C' ⊆ c + D`. If `Stab(C')` is infinite, it is a
closed infinite subset of the irreducible curve `C' - c`, hence equal to it, and again `C'` is a
translate of a one-dimensional connected algebraic subgroup. -/
theorem quot_diff_stab {N : ℕ} (C' : Set (Fin N → Kb)) (hC' : IsIrred C') (hd : varDim C' = 1)
    (hline : ∀ (c : Fin N → Kb) (L' : Set (Fin N → Kb)), IsConnAlgSubgroup L' → varDim L' = 1 →
      ¬ C' ⊆ transl c L') :
    varDim (diffVar C') = 2 ∧ (stabSet C').Finite :=
  QuotGeom.diff_stab C' hC' hd hline

variable (p : ℕ) [Fact p.Prime] [CharP Kb p] [PerfectRing Kb p] (w : ℕ)

/-- **The `𝒟`-line argument** (l. 386). Route: if `z_i ∈ c + L'` with `L'` one-dimensional, then
`L'` is the image of `𝔾_a` under additive polynomials `P_l ∈ k̄[τ_0]` (some nonconstant), so
`z_i = c + P(t_i)` with `h(t_i) ≤ h(z_i) + O(1)`, `[z] = P[t]` (`[c] = 0` since `M_i → ∞`), and
`u_l = (A'_l P)[t]` with `A'_l P ∈ 𝒟`. For two rows `l_1 ≠ l_2` (`s ≥ 2`) the skew field `𝒟` gives a
nonzero `R ∈ 𝒟^s` supported on `{l_1, l_2}` with `R[u] = 0`, against `hD`. -/
theorem quot_no_line (G' : ProdModule Fq Kb) (U : Ultrafilter ℕ) (M : ℕ → ℝ)
    (hU : UltraSetting U M) (S : Fin G.cd.ℓ → ℕ) (hs : 2 ≤ ∑ lam, S lam)
    (blk' : (Σ lam, Fin (S lam)) → Fin G'.cd.ℓ) (A' : ∀ l, G'.Idx (blk' l) → Einf G' (blk' l))
    (zq : ℕ → Fin G'.n → Kb) (hzh : ∀ k, hgt (Fq := Fq) U M (uPt U G' zq k) < ⊤)
    (xs : (Σ lam, Fin (S lam)) → ℕ → Kb) (hxs : ∀ l, hgtSeq (Fq := Fq) U M (xs l) < ⊤)
    (hrow : ∀ l, RowEqU p w U M G' (A' l) zq (xs l))
    (hD : ∀ R : (Σ lam, Fin (S lam)) → LL p U (Kb := Kb), (∀ l, IsInDL p U (R l)) →
        IsZeroInCompl (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U R
          (fun l => uSeq U (xs l)) → R = 0) :
    ∀ (c : Fin G'.n → Kb) (L' : Set (Fin G'.n → Kb)), IsConnAlgSubgroup L' → varDim L' = 1 →
      ¬ ∀ i, zq i ∈ transl c L' := by
  classical
  exact QuotLine.no_line p w U M hU G' (by rw [Fintype.card_sigma]; simpa using hs) blk' A' zq hzh
    xs hxs hrow hD

end Geometry

/-! ## The parent -/

theorem quotient_of_deps (hnfrel : NfrelStmt Fq Kb) : QuotientStmt.{v, w, z} Fq Kb := by
  intro G p _ _ _ w Ki _ _ _ _ _ _ hP hT hq qQ γ Cv K U M x S hbd A xs hAJ hAid hxs hAu hD
  have hs2 := sum_S_ge_two G hnfrel hP hT qQ γ Cv K U M x S hbd
  obtain ⟨hG, hmax, -⟩ := hbd.nf
  obtain ⟨G', π, blk', A', RL, T, hG', hmax', hπ, hπK, hπJ, hlin, hkerA, hTfin, hker, hJL, hpre,
    hhgt, htr⟩ :=
    quot_alg (Ki := Ki) G p w hP hT hq hG hmax qQ K hbd.good U M hbd.ultra S (by omega) A hAJ hAid
  obtain ⟨hirr, hdim, hfib⟩ := quot_curve G hP hT G' qQ γ Cv hbd.nf π hπ RL T hTfin hker hJL
  have hJ := quot_J G G' qQ γ Cv hbd.nf π hpre
  -- the case `σ = 1`
  have hx1 : (fun i => fun k => (AlgEquiv.refl : Kb ≃ₐ[K] Kb) (x i k)) = x := rfl
  have hxh : ∀ j, hgt (Fq := Fq) U M (uPt U G x j) < ⊤ := by
    intro j
    have := hgt_uPt_conj_lt_top G qQ γ Cv K U M x S hbd (fun _ => AlgEquiv.refl) j
    rwa [hx1] at this
  have hzh := hhgt x hxh
  have hrow : ∀ l, RowEqU p w U M G' (A' l) (fun i => polyMap π Kb (x i)) (xs l) := by
    intro l
    have := hAu (fun _ => AlgEquiv.refl) l
    rw [hx1] at this
    exact htr x (xs l) hxh l this
  have hline : ∀ (c : Fin G'.n → Kb) (L' : Set (Fin G'.n → Kb)), IsConnAlgSubgroup L' →
      varDim L' = 1 → ¬ zarCl (polyMap π Kb '' Cv) ⊆ transl c L' := by
    intro c L' hL' hL'd hsub
    refine quot_no_line G p w G' U M hbd.ultra S hs2 blk' A' (fun i => polyMap π Kb (x i)) hzh xs
      hxs hrow hD c L' hL' hL'd fun i => hsub ?_
    exact MvPolynomial.zeroLocus_vanishingIdeal_le _ ⟨x i, (hbd.opt i).2.1 rfl, rfl⟩
  obtain ⟨hD2, hstab⟩ := quot_diff_stab _ hirr hdim hline
  refine ⟨G', π, blk', A', hG', hmax', hπ, hπK, hπJ, hfib, hlin, hkerA, hirr, hdim, hJ, hD2, hstab,
    fun σ l => ?_⟩
  exact htr _ (xs l) (fun j => hgt_uPt_conj_lt_top G qQ γ Cv K U M x S hbd σ j) l (hAu σ l)

end

end ZilberPinkCurves.Quotient
