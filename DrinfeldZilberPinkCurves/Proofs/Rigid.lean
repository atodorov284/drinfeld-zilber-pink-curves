module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkCurves.Infra.Stmts
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.DimCoset
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.ALAux
public import DrinfeldZilberPinkLowDim.Proofs.Projection
public import DrinfeldZilberPinkLowDim.Proofs.Sec5BH
public import DrinfeldZilberPinkLowDim.Proofs.Sec9StabilizerAux
public import DrinfeldZilberPinkLowDim.Proofs.Sec9StabilizerLimit
public import DrinfeldZilberPinkCurves.Infra.RigidHeights
public import DrinfeldZilberPinkCurves.Infra.BdFinLarge
public import DrinfeldZilberPinkCurves.Proofs.PosOpenmap
public import DrinfeldZilberPinkCurves.Infra.Hnorm
public import DrinfeldZilberPinkLowDim.Proofs.Sec5PosCurves
public import DrinfeldZilberPinkCurves.Infra.RigidSiu
public import DrinfeldZilberPinkCurves.Infra.RigidGenDeg
public import DrinfeldZilberPinkLowDim.Proofs.Sec5BHPos
public import DrinfeldZilberPinkLowDim.Proofs.Sec5Continuity
public import DrinfeldZilberPinkLowDim.Proofs.Sec5ContinuityGen

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false

/-!
# `prop:rigid` (Proposition 7.5): rigidity of Galois pairs

Leaf D-RIGID of `goals/zp-curves`. Manuscript: Proposition 7.5 and its proof
(the manuscript, l. 401-421).

Setting: `z_i = π(x_i)`, `z'_i = π(σ_i x_i)`, `w_i = z'_i - z_i`, `C' = closure π(Cv)`.

## Structure of the proof

* `genIdeal U P`, `genCl U P`: the irreducible closed set in which a sequence is `𝒰`-generic
  ("every sequence of points of `X` is `𝒰`-generic in a unique irreducible closed subvariety",
  manuscript l. 151). Defined through the prime ideal of polynomials vanishing at `𝒰`-most terms.
* `const_case` (remaining case of the paper): if `w_i = c` for `𝒰`-most `i`, then `c ∈ 𝔖`.
* If `w` is not `𝒰`-eventually constant, `B = genCl U (z, z')` is irreducible, contained in
  `C' × C'`, not a point, hence `B = C' × C'` (`surface_case`) or `dim B = 1` (`curve_case`);
  both cases are contradictory.

Deviation (recorded in `MANUSCRIPT_ISSUES.md`): the paper splits by `dim B` and then, for a curve,
by whether `μ` is constant on `B`. Here the split is first by whether `w` is `𝒰`-eventually constant
(equivalent to `μ` constant on `B`), and the remaining case is handled without `B`.
-/

universe u v w z

namespace ZilberPinkCurves.Rigid

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5 ZilberPinkLowDim.Sec9Draft Filter MvPolynomial
open scoped ENNReal Topology

noncomputable section

/-! ## 1. The generic closure of a sequence -/

section Generic

variable {σ : Type*} {C : Type*} [Field C]

/-- The ideal of polynomials vanishing at `𝒰`-most terms of the sequence `P`. -/
def genIdeal (U : Ultrafilter ℕ) (P : ℕ → σ → C) : Ideal (MvPolynomial σ C) where
  carrier := {f | ∀ᶠ i in (U : Filter ℕ), eval (P i) f = 0}
  add_mem' := by
    intro f g hf hg
    filter_upwards [hf, hg] with i h1 h2
    simp only [map_add, h1, h2, add_zero]
  zero_mem' := by simp
  smul_mem' := by
    intro c f hf
    filter_upwards [hf] with i h1
    simp only [smul_eq_mul, map_mul, h1, mul_zero]

theorem mem_genIdeal {U : Ultrafilter ℕ} {P : ℕ → σ → C} {f : MvPolynomial σ C} :
    f ∈ genIdeal U P ↔ ∀ᶠ i in (U : Filter ℕ), eval (P i) f = 0 := Iff.rfl

theorem genIdeal_isPrime (U : Ultrafilter ℕ) (P : ℕ → σ → C) : (genIdeal U P).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one]
    intro h
    have h' := (mem_genIdeal.1 h)
    simp only [map_one, one_ne_zero] at h'
    obtain ⟨_, h⟩ := h'.exists
    exact h
  · intro f g hfg
    have h := mem_genIdeal.1 hfg
    have : ∀ᶠ i in (U : Filter ℕ), eval (P i) f = 0 ∨ eval (P i) g = 0 := by
      filter_upwards [h] with i hi
      rw [map_mul] at hi
      exact mul_eq_zero.1 hi
    rcases Ultrafilter.eventually_or.1 this with h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1

/-- **The generic closure** `genCl U P`: the irreducible closed set in which `P` is `𝒰`-generic. -/
def genCl (U : Ultrafilter ℕ) (P : ℕ → σ → C) : Set (σ → C) := zeroLocus C (genIdeal U P)

variable [IsAlgClosed C] [Finite σ]

theorem vanishingIdeal_genCl (U : Ultrafilter ℕ) (P : ℕ → σ → C) :
    vanishingIdeal C (genCl U P) = genIdeal U P := by
  unfold genCl
  rw [vanishingIdeal_zeroLocus_eq_radical]
  exact (genIdeal_isPrime U P).radical

theorem isIrred_genCl (U : Ultrafilter ℕ) (P : ℕ → σ → C) : IsIrred (genCl U P) := by
  refine ⟨⟨_, rfl⟩, ?_⟩
  rw [vanishingIdeal_genCl]
  exact genIdeal_isPrime U P

omit [IsAlgClosed C] [Finite σ] in
/-- A closed set containing `𝒰`-most terms contains the generic closure. -/
theorem genCl_subset {U : Ultrafilter ℕ} {P : ℕ → σ → C} {Z : Set (σ → C)} (hZ : IsZarClosed Z)
    (h : ∀ᶠ i in (U : Filter ℕ), P i ∈ Z) : genCl U P ⊆ Z := by
  obtain ⟨I, rfl⟩ := hZ
  apply zeroLocus_anti_mono
  intro f hf
  rw [mem_genIdeal]
  filter_upwards [h] with i hi
  exact (mem_zeroLocus_iff.1 hi) f hf

/-- A polynomial vanishing on the generic closure vanishes at `𝒰`-most terms. -/
theorem eventually_eval_eq_zero {U : Ultrafilter ℕ} {P : ℕ → σ → C} {f : MvPolynomial σ C}
    (hf : ∀ v ∈ genCl U P, eval v f = 0) : ∀ᶠ i in (U : Filter ℕ), eval (P i) f = 0 := by
  have : f ∈ vanishingIdeal C (genCl U P) := mem_vanishingIdeal_iff.2 hf
  rwa [vanishingIdeal_genCl] at this

/-- If the generic closure is a point `b`, then `P i = b` for `𝒰`-most `i`. -/
theorem eventually_eq_of_genCl_eq_singleton {U : Ultrafilter ℕ} {P : ℕ → σ → C} {b : σ → C}
    (h : genCl U P = {b}) : ∀ᶠ i in (U : Filter ℕ), P i = b := by
  have hj : ∀ j, ∀ᶠ i in (U : Filter ℕ), P i j = b j := by
    intro j
    have := eventually_eval_eq_zero (U := U) (P := P) (f := X j - MvPolynomial.C (b j)) (by
      intro v hv
      rw [h] at hv
      rw [Set.mem_singleton_iff.1 hv]
      simp)
    filter_upwards [this] with i hi
    simpa [sub_eq_zero] using hi
  have := Fintype.ofFinite σ
  have hall : ∀ᶠ i in (U : Filter ℕ), ∀ j, P i j = b j := Filter.eventually_all.2 hj
  filter_upwards [hall] with i hi
  exact funext hi

end Generic

/-! ## 2. Dimension of products and the trichotomy for `B ⊆ C' × C'` -/

section Dim

variable {σ : Type*} [Fintype σ] {C : Type*} [Field C] [IsAlgClosed C]

open WeakZilberPink.DimCoset WeakZilberPink.Optimal in
/-- `dim (V × J) ≤ dim V + dim J` (proved as `Optimal.varDim_prodSet_le`). -/
theorem varDim_prodPts_le {V J : Set (σ → C)} (hV : IsIrred V) (hJ : IsIrred J) :
    varDim (prodPts V J) ≤ varDim V + varDim J := by
  classical
  obtain ⟨a, ha⟩ := varDim_irred_nat hV
  obtain ⟨b, hb⟩ := varDim_irred_nat hJ
  rw [ha, hb]
  by_contra hlt
  have hlt' : ((a + b : ℕ) : WithBot ℕ∞) < varDim (prodPts V J) := by
    rw [not_le] at hlt; exact_mod_cast hlt
  have hk : ((a + b + 1 : ℕ) : WithBot ℕ∞) ≤ varDim (prodPts V J) := by
    by_contra h
    rw [not_le, FibreDim.withBot_lt_succ_iff] at h
    exact absurd hlt' (not_lt.2 h)
  obtain ⟨s, hscard, hs⟩ := exists_indepOn hk
  have h1 : IndepOn V s.toLeft :=
    indepOn_restrict (Z := prodPts V J) Sum.inl (fun z hz => hz.1)
      (fun i => ⟨Sum.inl i.1, Finset.mem_toLeft.1 i.2⟩)
      (fun a b h => Subtype.ext (Sum.inl_injective (congrArg Subtype.val h))) (fun _ => rfl) hs
  have h2 : IndepOn J s.toRight :=
    indepOn_restrict (Z := prodPts V J) Sum.inr (fun z hz => hz.2)
      (fun i => ⟨Sum.inr i.1, Finset.mem_toRight.1 i.2⟩)
      (fun a b h => Subtype.ext (Sum.inr_injective (congrArg Subtype.val h))) (fun _ => rfl) hs
  have c1 := card_le_varDim_of_indepOn hV h1
  have c2 := card_le_varDim_of_indepOn hJ h2
  rw [ha] at c1
  rw [hb] at c2
  have c1' : s.toLeft.card ≤ a := by exact_mod_cast c1
  have c2' : s.toRight.card ≤ b := by exact_mod_cast c2
  have := Finset.card_toLeft_add_card_toRight (u := s)
  omega

open WeakZilberPink.DimCoset in
/-- **Trichotomy.** An irreducible `B ⊆ C' × C'` for an irreducible curve `C'` that is not a point
is `C' × C'` or a curve. -/
theorem prod_trichotomy {C' : Set (σ → C)} {B : Set (σ ⊕ σ → C)} (hC' : IsIrred C') (hd : varDim C' = 1)
    (hB : IsIrred B) (hBsub : B ⊆ prodPts C' C') (hpt : ∀ b, B ≠ {b}) :
    B = prodPts C' C' ∨ varDim B = 1 := by
  have hne := WeakZilberPink.Optimal.irred_nonempty hC'
  have hPirr : IsIrred (prodPts C' C') := isIrred_prodPts hC' hC' hne hne
  have hPle := varDim_prodPts_le hC' hC'
  have hPge := add_le_varDim_prodPts hC' hC' hne hne
  rw [hd] at hPle hPge
  have hP2 : varDim (prodPts C' C') = ((2 : ℕ) : WithBot ℕ∞) :=
    le_antisymm (by simpa [one_add_one_eq_two] using hPle)
      (by simpa [one_add_one_eq_two] using hPge)
  obtain ⟨k, hk⟩ := WeakZilberPink.Optimal.varDim_irred_nat hB
  have hkle : k ≤ 2 := by
    have := WeakZilberPink.varDim_mono hBsub
    rw [hk, hP2] at this
    exact_mod_cast this
  have hk1 : 1 ≤ k := by
    by_contra h0
    obtain ⟨b, hb⟩ := WeakZilberPink.Optimal.irred_nonempty hB
    have hss : ({b} : Set (σ ⊕ σ → C)) ⊂ B := by
      refine ssubset_of_subset_of_ne (Set.singleton_subset_iff.2 hb) ?_
      intro h; exact hpt b h.symm
    have hlt := ZilberPink.Infra.varDim_lt_of_ssubset
      (WeakZilberPink.Anomalous.isIrred_singleton b) hB hss
    obtain ⟨k', hk'⟩ := WeakZilberPink.Optimal.varDim_irred_nat
      (WeakZilberPink.Anomalous.isIrred_singleton b)
    rw [hk, hk'] at hlt
    have : k' < k := by exact_mod_cast hlt
    omega
  rcases (show k = 1 ∨ k = 2 by omega) with h | h
  · right; rw [hk, h]; rfl
  · left
    exact WeakZilberPink.Intrinsic.eq_of_subset_of_varDim hB hPirr hBsub 2 (by rw [hk, h]) hP2

end Dim


/-! ## 2b. Generic closures of images -/

section GenericImage

variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb]

/-- `𝒰`-most terms lie in the generic closure (Hilbert basis theorem). -/
theorem eventually_mem_genCl {σ : Type*} [Finite σ] (U : Ultrafilter ℕ) (P : ℕ → σ → Kb) :
    ∀ᶠ i in (U : Filter ℕ), P i ∈ genCl U P := by
  classical
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (genIdeal U P) : (genIdeal U P).FG)
  have h1 : ∀ g ∈ s, ∀ᶠ i in (U : Filter ℕ), eval (P i) g = 0 := fun g hg =>
    mem_genIdeal.1 (hs ▸ Ideal.subset_span hg)
  filter_upwards [(Filter.eventually_all_finset s).2 h1] with i hi
  unfold genCl
  rw [← hs, mem_zeroLocus_iff]
  have hle : Ideal.span (s : Set (MvPolynomial σ Kb)) ≤ vanishingIdeal Kb {P i} := by
    rw [Ideal.span_le]
    intro g hg
    rw [SetLike.mem_coe, mem_vanishingIdeal_iff]
    intro y hy
    rw [Set.mem_singleton_iff.1 hy]
    exact hi g hg
  intro f hf
  exact (mem_vanishingIdeal_iff.1 (hle hf)) _ rfl

/-- `dim closure f(Y) ≤ dim Y` for irreducible `Y`, any finite index types (adapted from
`BdFinLarge.varDim_closure_image_le`). -/
theorem varDim_closure_image_le' {ι ρ : Type} [Finite ι] [Finite ρ]
    (f : ρ → MvPolynomial ι Kb) {Y : Set (ι → Kb)} (hY : IsIrred Y) :
    varDim (zeroLocus Kb (vanishingIdeal Kb (WeakZilberPink.polyMap f '' Y))) ≤ varDim Y := by
  haveI := hY.2
  rw [WeakZilberPink.varDim_closure]
  unfold varDim
  rw [WeakZilberPink.vanishingIdeal_image_polyMap]
  exact BdFinLarge.ringKrullDim_quotient_comap_le' _ _

/-- The generic closure of an image sequence has dimension at most that of the source. -/
theorem varDim_genCl_image_le {ι ρ : Type} [Finite ι] [Finite ρ] (U : Ultrafilter ℕ)
    (P : ℕ → ι → Kb) (f : ρ → MvPolynomial ι Kb) :
    varDim (genCl U (fun i => WeakZilberPink.polyMap f (P i))) ≤ varDim (genCl U P) := by
  refine le_trans (WeakZilberPink.varDim_mono ?_) (varDim_closure_image_le' f (isIrred_genCl U P))
  refine genCl_subset ⟨_, rfl⟩ ?_
  filter_upwards [eventually_mem_genCl U P] with i hi
  exact zeroLocus_vanishingIdeal_le _ ⟨P i, hi, rfl⟩

/-- A generic closure in `Kb^N` that is not a point and has dimension `≤ 1` is a curve. -/
theorem varDim_genCl_eq_one {N : ℕ} (U : Ultrafilter ℕ) (P : ℕ → Fin N → Kb)
    (hle : varDim (genCl U P) ≤ 1) (hnc : ∀ b, ¬ ∀ᶠ i in (U : Filter ℕ), P i = b) :
    varDim (genCl U P) = 1 := by
  refine le_antisymm hle ?_
  by_contra h1
  obtain ⟨b, hb⟩ := Proofs.Projection.eq_singleton_of_varDim_lt_one (isIrred_genCl U P) h1
  exact hnc b (eventually_eq_of_genCl_eq_singleton hb)

end GenericImage


/-! ## 2c. The surface `C' × C'` in `𝔸^{n+n}` -/

section SurfaceSetup

variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb]

/-- `C' × C' ⊆ 𝔸^{n+n}` (as in `goals/zp-curves/reviews/HYPAUDIT_proposals.lean`, `prodSet`). -/
def prodSetC {n : ℕ} (C' : Set (Fin n → Kb)) : Set (Fin (n + n) → Kb) :=
  {x | (fun i => x (Fin.castAdd n i)) ∈ C' ∧ (fun i => x (Fin.natAdd n i)) ∈ C'}

/-- `μ(v, v') = v' - v` (as in `HYPAUDIT_proposals.lean`, `diffSubst`). -/
def diffSubstC (n : ℕ) : Fin n → MvPolynomial (Fin (n + n)) Kb :=
  fun i => X (Fin.natAdd n i) - X (Fin.castAdd n i)

theorem elim_symm_eq_append {n : ℕ} (a b : Fin n → Kb) (k : Fin (n + n)) :
    Sum.elim a b (finSumFinEquiv.symm k) = Fin.append a b k := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · rw [finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl, Fin.append_left]
  · rw [finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr, Fin.append_right]

theorem polyMap_diffSubstC {n : ℕ} (x : Fin (n + n) → Kb) :
    ZilberPinkLowDim.polyMap (diffSubstC (Kb := Kb) n) Kb x =
      fun i => x (Fin.natAdd n i) - x (Fin.castAdd n i) := by
  funext i
  simp [ZilberPinkLowDim.polyMap, diffSubstC]

/-- `closure μ(C' × C') = D_{C'}`. -/
theorem imgVar_prodSetC {n : ℕ} (C' : Set (Fin n → Kb)) :
    Sec5.TwoIneqB.imgVar (prodSetC C') (diffSubstC n) = diffVar C' := by
  unfold Sec5.TwoIneqB.imgVar diffVar zarCl
  congr 2
  ext z
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨_, h2, _, h1, polyMap_diffSubstC x⟩
  · rintro ⟨c₁, h1, c₂, h2, rfl⟩
    have hl : (fun i => Fin.append c₂ c₁ (Fin.castAdd n i)) = c₂ :=
      funext fun i => Fin.append_left c₂ c₁ i
    have hr : (fun i => Fin.append c₂ c₁ (Fin.natAdd n i)) = c₁ :=
      funext fun i => Fin.append_right c₂ c₁ i
    refine ⟨Fin.append c₂ c₁, ⟨by rw [hl]; exact h2, by rw [hr]; exact h1⟩, ?_⟩
    rw [polyMap_diffSubstC]
    funext i
    rw [Fin.append_left, Fin.append_right, Pi.sub_apply]

/-- The pair sequence `(z_i, z'_i)` in `𝔸^{n+n}`. -/
def pairSeq {n : ℕ} (zs zs' : ℕ → Fin n → Kb) : ℕ → Fin (n + n) → Kb :=
  fun i => Fin.append (zs i) (zs' i)

/-- If the pairs are `𝒰`-generic in `C' × C'` (as a subset of `𝔸^{n ⊕ n}`), they are `𝒰`-generic
in `prodSetC C'`. -/
theorem genCl_pairSeq {n : ℕ} {U : Ultrafilter ℕ} {C' : Set (Fin n → Kb)} (hC' : IsIrred C')
    {zs zs' : ℕ → Fin n → Kb} (hz : ∀ i, zs i ∈ C') (hz' : ∀ i, zs' i ∈ C')
    (hgen : genCl U (fun i => Sum.elim (zs i) (zs' i)) = WeakZilberPink.DimCoset.prodPts C' C') :
    genCl U (pairSeq zs zs') = prodSetC C' := by
  have hcl : C' = zeroLocus Kb (vanishingIdeal Kb C') :=
    (Intrinsic.zeroLocus_vanishingIdeal_of_closed hC'.1).symm
  apply Set.Subset.antisymm
  · intro v hv
    have key : ∀ (j : Fin n → Fin (n + n)) (zz : ℕ → Fin n → Kb), (∀ i, zz i ∈ C') →
        (∀ i, (fun k => pairSeq zs zs' i (j k)) = zz i) → (fun k => v (j k)) ∈ C' := by
      intro j zz hzz hj
      rw [hcl, mem_zeroLocus_iff]
      intro g hg
      have hmem : rename j g ∈ genIdeal U (pairSeq zs zs') := by
        rw [mem_genIdeal]
        refine Eventually.of_forall fun i => ?_
        rw [eval_rename]
        change eval (fun k => pairSeq zs zs' i (j k)) g = 0
        rw [hj i]
        exact (mem_vanishingIdeal_iff.1 hg) _ (hzz i)
      have := (mem_zeroLocus_iff.1 hv) _ hmem
      rw [aeval_rename] at this
      exact this
    exact ⟨key (Fin.castAdd n) zs hz (fun i => funext fun k => Fin.append_left _ _ k),
      key (Fin.natAdd n) zs' hz' (fun i => funext fun k => Fin.append_right _ _ k)⟩
  · intro x hx
    rw [genCl, mem_zeroLocus_iff]
    intro f hf
    have hf' : rename finSumFinEquiv.symm f ∈
        vanishingIdeal Kb (WeakZilberPink.DimCoset.prodPts C' C') := by
      rw [← hgen, vanishingIdeal_genCl, mem_genIdeal]
      filter_upwards [mem_genIdeal.1 hf] with i hi
      rw [eval_rename]
      have : (Sum.elim (zs i) (zs' i) ∘ finSumFinEquiv.symm) = pairSeq zs zs' i := by
        funext k; exact elim_symm_eq_append _ _ k
      rw [this]; exact hi
    have h1 := (mem_vanishingIdeal_iff.1 hf') (Sum.elim (fun i => x (Fin.castAdd n i))
      (fun i => x (Fin.natAdd n i))) (WeakZilberPink.DimCoset.elim_mem_prodPts hx.1 hx.2)
    rw [aeval_rename] at h1
    have : (Sum.elim (fun i => x (Fin.castAdd n i)) (fun i => x (Fin.natAdd n i)) ∘
        finSumFinEquiv.symm) = x := by
      funext k
      rw [Function.comp_apply, elim_symm_eq_append]
      exact congrFun Fin.append_castAdd_natAdd k
    rw [this] at h1
    exact h1

/-- `dim (C' × C') = 2` for an irreducible curve `C'`. -/
theorem varDim_prodPts_two {σ : Type*} [Fintype σ] {C' : Set (σ → Kb)} (hC' : IsIrred C')
    (hd : varDim C' = 1) :
    varDim (WeakZilberPink.DimCoset.prodPts C' C') = ((2 : ℕ) : WithBot ℕ∞) := by
  have hne := WeakZilberPink.Optimal.irred_nonempty hC'
  have hPle := varDim_prodPts_le hC' hC'
  have hPge := WeakZilberPink.DimCoset.add_le_varDim_prodPts hC' hC' hne hne
  rw [hd] at hPle hPge
  exact le_antisymm (by simpa [one_add_one_eq_two] using hPle)
    (by simpa [one_add_one_eq_two] using hPge)

/-- `dim prodSetC C' = 2`. -/
theorem varDim_prodSetC {n : ℕ} {U : Ultrafilter ℕ} {C' : Set (Fin n → Kb)} (hC' : IsIrred C')
    (hd : varDim C' = 1) {zs zs' : ℕ → Fin n → Kb} (hz : ∀ i, zs i ∈ C') (hz' : ∀ i, zs' i ∈ C')
    (hgen : genCl U (fun i => Sum.elim (zs i) (zs' i)) = WeakZilberPink.DimCoset.prodPts C' C') :
    varDim (prodSetC C') = ((2 : ℕ) : WithBot ℕ∞) := by
  rw [← genCl_pairSeq hC' hz hz' hgen]
  let ρ : Fin (n + n) → MvPolynomial (Fin n ⊕ Fin n) Kb := fun k => X (finSumFinEquiv.symm k)
  let ρ' : Fin n ⊕ Fin n → MvPolynomial (Fin (n + n)) Kb := fun j => X (finSumFinEquiv j)
  have h1 : (fun i => WeakZilberPink.polyMap ρ (Sum.elim (zs i) (zs' i))) = pairSeq zs zs' := by
    funext i k
    simp only [WeakZilberPink.polyMap, ρ, eval_X]
    exact elim_symm_eq_append _ _ k
  have h2 : (fun i => WeakZilberPink.polyMap ρ' (pairSeq zs zs' i)) =
      fun i => Sum.elim (zs i) (zs' i) := by
    funext i j
    rcases j with j | j
    · simp only [WeakZilberPink.polyMap, ρ', eval_X, finSumFinEquiv_apply_left, pairSeq,
        Fin.append_left, Sum.elim_inl]
    · simp only [WeakZilberPink.polyMap, ρ', eval_X, finSumFinEquiv_apply_right, pairSeq,
        Fin.append_right, Sum.elim_inr]
  have hle := varDim_genCl_image_le U (fun i => Sum.elim (zs i) (zs' i)) ρ
  have hge := varDim_genCl_image_le U (pairSeq zs zs') ρ'
  rw [h1] at hle
  rw [h2, hgen, varDim_prodPts_two hC' hd] at hge
  rw [hgen, varDim_prodPts_two hC' hd] at hle
  exact le_antisymm hle hge

end SurfaceSetup

/-! ## 3. The remaining case: `w` eventually constant -/

section Const

variable {N : ℕ} {Kb : Type v} [Field Kb] [IsAlgClosed Kb]

omit [IsAlgClosed Kb] in
/-- A finite set of indices is not in a nonprincipal ultrafilter. -/
theorem not_mem_of_finite {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite) {s : Set ℕ}
    (hs : s.Finite) (h : s ∈ (U : Filter ℕ)) : False := by
  have hc := hU hs.compl_mem_cofinite
  have h2 := Filter.inter_mem h hc
  rw [Set.inter_compl_self] at h2
  exact U.neBot.ne (Filter.empty_mem_iff_bot.1 h2)

/-- A sequence in an irreducible curve that takes every value only finitely often is `𝒰`-generic
in the curve (for a nonprincipal `𝒰`). -/
theorem genCl_eq_of_finite_fibres {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite)
    {C' : Set (Fin N → Kb)} (hC' : IsIrred C') (hd : varDim C' = 1) {y : ℕ → Fin N → Kb}
    (hy : ∀ i, y i ∈ C') (hfin : ∀ b, {i | y i = b}.Finite) : genCl U y = C' := by
  have hsub : genCl U y ⊆ C' := genCl_subset hC'.1 (Eventually.of_forall hy)
  have hirr := isIrred_genCl U y
  refine Sec5BH.eq_of_subset_of_varDim_le hirr hC' hsub ?_
  rw [hd]
  by_contra h1
  obtain ⟨b, hb⟩ := Proofs.Projection.eq_singleton_of_varDim_lt_one hirr h1
  have hev := eventually_eq_of_genCl_eq_singleton hb
  have : {i | y i = b} ∈ (U : Filter ℕ) := hev
  have hc := hU (hfin b).compl_mem_cofinite
  have h2 := Filter.inter_mem this hc
  rw [Set.inter_compl_self] at h2
  exact U.neBot.ne (Filter.empty_mem_iff_bot.1 h2)

/-- **Remaining case of `prop:rigid`.** If `z_i ∈ C'`, `z_i + c ∈ C'` for `𝒰`-most `i`, and `z`
takes every value only finitely often, then `C' + c = C'`. -/
theorem mem_stabSet_of_eventually {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite)
    {C' : Set (Fin N → Kb)} (hC' : IsIrred C') (hd : varDim C' = 1) {y : ℕ → Fin N → Kb}
    (hy : ∀ i, y i ∈ C') (hfin : ∀ b, {i | y i = b}.Finite) (c : Fin N → Kb)
    (hc : ∀ᶠ i in (U : Filter ℕ), y i + c ∈ C') : c ∈ stabSet C' := by
  have hgen := genCl_eq_of_finite_fibres hU hC' hd hy hfin
  have hsub : C' ⊆ transl (-c) C' := by
    have h0 : genCl U y ⊆ transl (-c) C' := by
      refine genCl_subset (ALProof.isZarClosed_transl (-c) hC'.1) ?_
      filter_upwards [hc] with i hi
      exact ⟨y i + c, hi, by simp⟩
    rwa [hgen] at h0
  have hsub' : transl c C' ⊆ C' := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨u, hu, huv⟩ := hsub hv
    rw [← huv]
    simpa using hu
  have hirr := ALProof.isIrred_transl c hC'
  exact Sec5BH.eq_of_subset_of_varDim_le hirr hC' hsub' (by rw [varDim_transl, hd])

end Const

/-! ## 4. Galois conjugates -/

section Galois

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]

omit [Fintype Fq] in
/-- Evaluating a polynomial with coefficients in `K` commutes with `σ ∈ Aut(k̄/K)`. -/
theorem eval_galois {σ' : Type*} (K : IntermediateField (RatFunc Fq) Kb) (σ : Kb ≃ₐ[K] Kb)
    (f : MvPolynomial σ' Kb) (hf : ∀ m, f.coeff m ∈ K) (x : σ' → Kb) :
    eval (fun j => σ (x j)) f = σ (eval x f) := by
  classical
  rw [eval_eq, eval_eq, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, map_prod]
  congr 1
  · exact (σ.commutes ⟨f.coeff m, hf m⟩).symm
  · exact Finset.prod_congr rfl fun j _ => by rw [map_pow]

omit [Fintype Fq] in
/-- A set defined over `K` is stable under `Aut(k̄/K)`. -/
theorem galois_mem_of_definedOver {σ' : Type*} (K : IntermediateField (RatFunc Fq) Kb)
    {V : Set (σ' → Kb)} (hV : IsDefinedOver K V) (σ : Kb ≃ₐ[K] Kb) {x : σ' → Kb} (hx : x ∈ V) :
    (fun j => σ (x j)) ∈ V := by
  obtain ⟨S, hS, rfl⟩ := hV
  rw [mem_zeroLocus_iff] at hx ⊢
  have hle : Ideal.span S ≤ vanishingIdeal Kb {fun j => σ (x j)} := by
    rw [Ideal.span_le]
    intro f hf
    rw [SetLike.mem_coe, mem_vanishingIdeal_iff]
    intro y hy
    rw [Set.mem_singleton_iff.1 hy]
    change eval _ f = 0
    rw [eval_galois K σ f (hS f hf), show eval x f = 0 from hx f (Ideal.subset_span hf), map_zero]
  intro f hf
  exact (mem_vanishingIdeal_iff.1 (hle hf)) _ rfl

omit [Fintype Fq] in
/-- A polynomial map with coefficients in `K` commutes with `σ ∈ Aut(k̄/K)`. -/
theorem polyMap_galois {m n : ℕ} (K : IntermediateField (RatFunc Fq) Kb)
    (π : Fin m → MvPolynomial (Fin n) Kb) (hπ : ∀ k mm, (π k).coeff mm ∈ K) (σ : Kb ≃ₐ[K] Kb)
    (x : Fin n → Kb) : polyMap π Kb (fun j => σ (x j)) = fun k => σ (polyMap π Kb x k) := by
  funext k
  exact eval_galois K σ (π k) (hπ k) x

end Galois

/-! ## 5. The sub-lemmas of `prop:rigid` and the assembly -/

section Main

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

local notation "hS" => ZilberPink.Infra.FFHeight.stdHeight Fq Kb

/-- **`s ≥ 2`** for the Section 7 setting: the number `s = ∑_λ S_λ` of rows of `A'` is at least
`2`. Route: `S_λ = s_λ(x_i)` (`BDSetting.split`), `dim ⟨x_i⟩ + ∑_λ s_λ(x_i) = n`
([LD, Lemma 3.1(e)], `PointClosureProof.normalized_point_closure_proof`), and
`dim ⟨x_i⟩ + 2 ≤ n` for optimal points of a curve in normal form (`lem:nfrel`). -/
theorem card_rows_ge_two (hnf : NfrelStmt.{v, w} Fq Kb) (G : ProdModule Fq Kb)
    (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq)
    (qQ : Fin G.n → Bool) (γ : Fin G.n → Kb) (Cv : Set (Fin G.n → Kb))
    (K : IntermediateField (RatFunc Fq) Kb) (U : Ultrafilter ℕ) (M : ℕ → ℝ)
    (x : ℕ → Fin G.n → Kb) (S : Fin G.cd.ℓ → ℕ) (hbd : BDSetting G qQ γ Cv K U M x S) :
    2 ≤ Fintype.card (Σ lam, Fin (S lam)) := by
  have h1 := ((hnf G hP hT qQ γ Cv hbd.nf).1 (x 0) (hbd.opt 0)).1
  have h2 := (PointClosureProof.normalized_point_closure_proof G hP hT hbd.nf.1 hbd.nf.2.1
    (x 0)).2.1
  have h3 : Fintype.card (Σ lam, Fin (S lam)) = sTot G Kb (x 0) := by
    rw [Fintype.card_sigma]
    unfold sTot
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [Fintype.card_fin, hbd.split 0 lam]
  omega


/-- **Height comparison along `π` on the curve `C_0`** (proof of `hhat_bounds`). For a nonconstant
coordinate `y_j` on `Cv`: `ĥ_{G'}(π y)` and `ĥ_G(y)` are both linearly comparable to `h(y_j)` on
`Cv`, as soon as `closure π(Cv)` is a curve (so some `π_k` is nonconstant on `Cv`). -/
theorem quot_point_cmp (G G' : ProdModule Fq Kb) (Cv : Set (Fin G.n → Kb)) (hCirr : IsIrred Cv)
    (hCd : varDim Cv = 1) (π : Fin G'.n → MvPolynomial (Fin G.n) Kb)
    (hC' : varDim (zarCl (polyMap π Kb '' Cv)) = 1) :
    ∃ (j : Fin G.n) (A₁ B₁ A₂ B₂ A₃ B₃ D : ℝ), 0 < A₁ ∧ 0 < A₂ ∧ 0 < A₃ ∧ ∀ y ∈ Cv,
      hhat G' (polyMap π Kb y) ≤ A₂ * hS (y j) + B₂ ∧
      hS (y j) ≤ A₃ * hhat G' (polyMap π Kb y) + B₃ ∧
      hS (y j) ≤ hhat G y + D ∧ hhat G y ≤ A₁ * hS (y j) + B₁ := by
  classical
  obtain ⟨j, hj⟩ := CurveHeight.exists_nonconst_coord Cv hCirr hCd
  have hk₀ : ∃ k₀, 0 < genDeg Cv (fun _ : Unit => π k₀) := by
    by_contra hcon
    push Not at hcon
    have hc : ∀ k, ∃ c : Kb, ∀ y ∈ Cv, eval y (π k) = c := fun k =>
      (CurveHeight.genDeg_eq_zero_iff Cv hCirr hCd (π k)).1 (Nat.le_zero.1 (hcon k))
    choose c hc using hc
    have hsub : polyMap π Kb '' Cv ⊆ {c} := by
      rintro _ ⟨y, hy, rfl⟩
      funext k
      exact hc k y hy
    have hcl : zarCl (polyMap π Kb '' Cv) ⊆ {c} := by
      have h1 : zarCl (polyMap π Kb '' Cv) ⊆ zarCl ({c} : Set (Fin G'.n → Kb)) :=
        zeroLocus_anti_mono (vanishingIdeal_anti_mono hsub)
      rwa [show zarCl ({c} : Set (Fin G'.n → Kb)) = {c} from
        Intrinsic.zeroLocus_vanishingIdeal_of_closed (Anomalous.isIrred_singleton c).1] at h1
    have := WeakZilberPink.varDim_mono hcl
    rw [hC', ZilberPinkLowDim.OptimalProofs.varDim_singleton] at this
    exact absurd this (by decide)
  obtain ⟨k₀, hk₀⟩ := hk₀
  obtain ⟨CG, hCG⟩ := ZilberPink.Infra.FFHeight.exists_abs_canHeightProd_sub_le G.φ
  obtain ⟨CG', hCG'⟩ := ZilberPink.Infra.FFHeight.exists_abs_canHeightProd_sub_le G'.φ
  obtain ⟨A₁, B₁, hA₁, h₁⟩ := RigidHeights.curve_sum_le (Fq := Fq) Cv hCirr hCd j hj
    (fun k => (X k : MvPolynomial (Fin G.n) Kb))
  obtain ⟨A₂, B₂, hA₂, h₂⟩ := RigidHeights.curve_sum_le (Fq := Fq) Cv hCirr hCd j hj π
  obtain ⟨A₃, B₃, hA₃, h₃⟩ := RigidHeights.curve_le_sum (Fq := Fq) Cv hCirr hCd j hj π k₀ hk₀
  refine ⟨j, A₁, B₁ + CG, A₂, B₂ + CG', A₃, A₃ * CG' + B₃, CG, hA₁, hA₂, hA₃, fun y hy => ?_⟩
  have ePi : ∀ k, polyMap π Kb y k = eval y (π k) := fun k => rfl
  have e1 := abs_le.1 (hCG y)
  have e2 := abs_le.1 (hCG' (polyMap π Kb y))
  have s1 := h₁ y hy
  simp only [eval_X] at s1
  have s2 := h₂ y hy
  have s3 := h₃ y hy
  simp only [← ePi] at s2 s3
  have hsj : hS (y j) ≤ ∑ k, hS (y k) :=
    Finset.single_le_sum (f := fun k => hS (y k))
      (fun k _ => ZilberPink.Infra.FFHeight.stdHeight_nonneg (Fq := Fq) _) (Finset.mem_univ j)
  have hh : hhat G y = ZilberPink.Infra.FFHeight.canHeightProd G.φ y := rfl
  have hh' : hhat G' (polyMap π Kb y) =
      ZilberPink.Infra.FFHeight.canHeightProd G'.φ (polyMap π Kb y) := rfl
  refine ⟨by rw [hh']; linarith, ?_, by rw [hh]; linarith, by rw [hh]; linarith⟩
  rw [hh']
  nlinarith


/-- The relation system `L_Γ` of the rows constant on `Γ` (`J_Γ = H_{L_Γ}`): `c` with
`c β ∈ N_Γ ⊗ E_λ` (as in `Sec5PosCurves.rank_lt_of_not_altI`). -/
def relSysConst (G' : ProdModule Fq Kb) (hG' : IsNormalized G') (Γ : Set (Fin G'.n → Kb)) :
    G'.RelSys :=
  ⟨fun lam => (Sec5PosCurves.constSub G' Γ lam).comap (Sec5PosCurves.betaEquiv G' hG' lam).toLinearMap⟩

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- `∑_j ι(b)_j u_j` over all coordinates is the sum over the block (copied from
`DiffPos.sum_iotaRow`). -/
theorem sum_iotaRow' (G : ProdModule Fq Kb) (Ki' : Type*) [NormedField Ki'] [Algebra Kb Ki']
    {lam : Fin G.cd.ℓ} (b : G.Idx lam → Einf G lam) (u : Fin G.n → Ki') :
    ∑ j, iotaRow G Ki' b j * u j = ∑ j : G.Idx lam, iotaE G Ki' lam (b j) * u j.1 := by
  classical
  unfold iotaRow
  simp only [dite_mul, zero_mul]
  set g : Fin G.n → Ki' := fun x => if h : G.cd.cls x = lam then
    iotaE G Ki' lam (b ⟨x, h⟩) * u x else 0 with hg
  change ∑ x, g x = _
  have h1 : ∑ x, g x = ∑ x ∈ Finset.univ.filter (fun x => G.cd.cls x = lam), g x := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : G.cd.cls x = lam
    · simp [hg, h]
    · simp [hg, h]
  rw [h1, Finset.sum_subtype (Finset.univ.filter (fun x => G.cd.cls x = lam))
    (p := fun x => G.cd.cls x = lam) (by simp) g]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [hg, dif_pos x.2]

/-- **Rows in `N_Γ ⊗ E_{λ,∞}` kill `Lie J_Γ`.** If `dist(b, N_Γ ⊗ E_{λ,∞}) = 0`, then
`ι(b)` vanishes on `L_Γ ⊗ C_∞`. -/
theorem lie_killed_of_dist_zero (G' : ProdModule Fq Kb) (hG' : IsNormalized G')
    {Ki : Type z} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
    [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]
    (Γ : Set (Fin G'.n → Kb)) {lam : Fin G'.cd.ℓ} (b : G'.Idx lam → Einf G' lam)
    (hb : distInfC G' (constSubC G' Γ lam) b = 0) (v : Fin G'.n → Ki)
    (hv : v ∈ (relSysConst G' hG' Γ).lieSet (C := Ki)) :
    ∑ j, iotaRow G' Ki b j * v j = 0 := by
  classical
  have hd : ∀ d ∈ constSubC G' Γ lam,
      ∑ j : G'.Idx lam, algebraMap Kb Ki (d j : Kb) * v j.1 = 0 := by
    intro d hdS
    have hc : (Sec5PosCurves.betaEquiv G' hG' lam).symm d ∈ (relSysConst G' hG' Γ).R lam := by
      show (Sec5PosCurves.betaEquiv G' hG' lam) ((Sec5PosCurves.betaEquiv G' hG' lam).symm d) ∈
        Sec5PosCurves.constSub G' Γ lam
      rw [LinearEquiv.apply_symm_apply]
      exact hdS
    have h0 := (FormalCriterion.mem_subspace_iff G' _ _).1 hv lam _ hc
    rw [FormalCriterion.form_apply] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hdj : d j = (Sec5PosCurves.betaEquiv G' hG' lam)
        ((Sec5PosCurves.betaEquiv G' hG' lam).symm d) j := by simp
    have hm : G'.m j.1 = 1 := hG'.1 j.1
    conv_lhs => rw [hdj]
    simp only [Sec5PosCurves.betaEquiv, Sec5PosCurves.betaE, LinearEquiv.piCongrRight_apply,
      LinearEquiv.smulOfNeZero_apply, WeakZilberPink.ProdModule.nu, hm, pow_one, smul_eq_mul,
      IntermediateField.coe_mul, map_mul]
    ring
  rw [sum_iotaRow']
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  set S : ℝ := ∑ j : G'.Idx lam, ‖v j.1‖ with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => norm_nonneg _
  have hne : {t | ∃ c ∈ constSubC G' Γ lam, t = rowNorm G' (fun i => b i - coeE G' (c i))}.Nonempty :=
    ⟨_, 0, (constSubC G' Γ lam).zero_mem, rfl⟩
  have hlt : sInf {t | ∃ c ∈ constSubC G' Γ lam, t = rowNorm G' (fun i => b i - coeE G' (c i))} <
      ε / (S + 1) := by
    have : distInfC G' (constSubC G' Γ lam) b = sInf _ := rfl
    rw [← this, hb]; positivity
  obtain ⟨t, ⟨d, hdS, rfl⟩, ht⟩ := exists_lt_of_csInf_lt hne hlt
  have heq : ∑ j : G'.Idx lam, iotaE G' Ki lam (b j) * v j.1 =
      ∑ j : G'.Idx lam, (iotaE G' Ki lam (b j) - algebraMap Kb Ki (d j : Kb)) * v j.1 := by
    simp only [sub_mul, Finset.sum_sub_distrib, hd d hdS, sub_zero]
  rw [heq, zero_add]
  have hbound : ∀ j : G'.Idx lam, ‖iotaE G' Ki lam (b j) - algebraMap Kb Ki (d j : Kb)‖ ≤
      rowNorm G' (fun i => b i - coeE G' (d i)) := fun j =>
    (PosOpenmap.norm_iotaE_sub_le G' lam (b j) (d j)).trans
      (le_ciSup (f := fun i => ‖b i - coeE G' (d i)‖) (Set.finite_range _).bddAbove j)
  calc ‖∑ j : G'.Idx lam, (iotaE G' Ki lam (b j) - algebraMap Kb Ki (d j : Kb)) * v j.1‖
      ≤ ∑ j : G'.Idx lam, ‖(iotaE G' Ki lam (b j) - algebraMap Kb Ki (d j : Kb)) * v j.1‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j : G'.Idx lam, rowNorm G' (fun i => b i - coeE G' (d i)) * ‖v j.1‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hbound j) (norm_nonneg _)
    _ = rowNorm G' (fun i => b i - coeE G' (d i)) * S := by rw [Finset.mul_sum]
    _ ≤ ε / (S + 1) * S := mul_le_mul_of_nonneg_right ht.le hS0
    _ ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith


/-- `Γ ⊆ p + J_Γ` for the relation system of the rows constant on `Γ` (copied from the proof of
`Sec5PosCurves.rank_lt_of_not_altI`). -/
theorem subset_transl_specialSet_const (G' : ProdModule Fq Kb) (hG' : IsNormalized G')
    (Γ : Set (Fin G'.n → Kb)) (hΓ : IsIrred Γ) {p : Fin G'.n → Kb} (hp : p ∈ Γ) :
    Γ ⊆ transl p ((relSysConst G' hG' Γ).specialSet Kb) := by
  classical
  obtain ⟨s', Nr, pc, hpc, hrow, hrel, -, -, -, -, -, hid⟩ :=
    QuotientProof.exists_pivot_package G' (C := Kb) hG' (relSysConst G' hG' Γ)
  intro x hx
  have hY : IsIrred (transl (-p) Γ) := Periodic.isIrred_transl hΓ (-p)
  have hmem : -p + x ∈ idComp (kerRows G' Kb Nr) := by
    refine Set.mem_sUnion.2 ⟨transl (-p) Γ, ⟨hY, ⟨p, hp, neg_add_cancel p⟩, ?_⟩, ⟨x, hx, rfl⟩⟩
    intro y hy lam k
    obtain ⟨c, hc, hcN⟩ := hrel lam k
    refine Sec5PosCurves.rowMap_eq_zero_of_constSub G' Γ hΓ (hrow lam k)
      (d := Sec5PosCurves.betaEquiv G' hG' lam c) hc (fun j => ?_) hp y hy
    rw [hcN j]
    simp [Sec5PosCurves.betaEquiv, Sec5PosCurves.betaE, mul_comm]
  rw [hid] at hmem
  exact ⟨-p + x, hmem, by simp⟩

omit [Fintype Fq] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- **Modifying a sequence off a `𝒰`-large set** so that a property holds for every index,
keeping the standing assumptions on `M`. -/
theorem modify_seq {X : Type*} {U : Ultrafilter ℕ} {M : ℕ → ℝ} (hU : UltraSetting U M)
    (w : ℕ → X) (Q : X → ℝ → Prop) (hQ : ∀ᶠ i in (U : Filter ℕ), Q (w i) (M i)) :
    ∃ (w' : ℕ → X) (M' : ℕ → ℝ), UltraSetting U M' ∧ (∀ i, Q (w' i) (M' i)) ∧
      ∀ᶠ i in (U : Filter ℕ), w' i = w i ∧ M' i = M i := by
  classical
  set Sg := {i | Q (w i) (M i)}
  have hinf : Sg.Infinite := fun hfin => not_mem_of_finite hU.1 hfin hQ
  have hex : ∀ i, ∃ k ∈ Sg, i < k := fun i => hinf.exists_gt i
  let g : ℕ → ℕ := fun i => if i ∈ Sg then i else Classical.choose (hex i)
  have hgS : ∀ i, g i ∈ Sg := fun i => by
    by_cases h : i ∈ Sg
    · simp [g, h]
    · simp only [g, h, ite_false]; exact (Classical.choose_spec (hex i)).1
  have hgi : ∀ i, i ≤ g i := fun i => by
    by_cases h : i ∈ Sg
    · simp [g, h]
    · simp only [g, h, ite_false]; exact (Classical.choose_spec (hex i)).2.le
  refine ⟨fun i => w (g i), fun i => M (g i), ⟨hU.1, fun i => hU.2.1 _, ?_⟩, fun i => hgS i, ?_⟩
  · refine tendsto_atTop_atTop.2 fun T => ?_
    obtain ⟨K, hK⟩ := tendsto_atTop_atTop.1 hU.2.2 T
    exact ⟨K, fun i hi => hK _ (hi.trans (hgi i))⟩
  · filter_upwards [hQ] with i hi
    have : g i = i := by simp [g, show i ∈ Sg from hi]
    simp [this]


/-! ### Integral approximations of `Q_λ b` (case `B = C' × C'`) -/

omit [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- `|Q_λ| = q^{N L / r_λ}`. -/
theorem norm_coeE_QEH (G : ProdModule Fq Kb) (lam : Fin G.cd.ℓ) (Nn L : ℕ) :
    ‖coeE G (Sec5BHPos.QEH G lam Nn L)‖ =
      (Fintype.card Fq : ℝ) ^ (Nn * L / (G.cd.ψ lam).r) := by
  have : FiniteDimensional (RatFunc Fq) (G.E lam) :=
    endField_finiteDimensional_rel (G.cd.ψ lam) (G.cd.ψ_s lam)
  have hne : algebraMap (Polynomial Fq) (RatFunc Fq) (Polynomial.X ^ (Nn * L / (G.cd.ψ lam).r))
      ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).2
        (pow_ne_zero _ Polynomial.X_ne_zero)
  rw [Sec5.norm_coeE]
  show absE (G.E lam) (algebraMap (RatFunc Fq) Kb (algebraMap (Polynomial Fq) (RatFunc Fq)
    (Polynomial.X ^ (Nn * L / (G.cd.ψ lam).r)))) = _
  rw [Sec5.absE_algebraMap _ _ hne, RatFunc.intDegree_polynomial, Polynomial.natDegree_X_pow,
    zpow_natCast]

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- `|Q_λ|^{r_λ} = q^{N L}` when `r_λ ∣ L`. -/
theorem absApow_QEH (G : ProdModule Fq Kb) (lam : Fin G.cd.ℓ) (Nn L : ℕ)
    (hrL : (G.cd.ψ lam).r ∣ L) :
    absApow G lam (Polynomial.X ^ (Nn * L / (G.cd.ψ lam).r)) =
      (Fintype.card Fq : ℝ) ^ (Nn * L) := by
  unfold absApow
  rw [Polynomial.natDegree_X_pow, Nat.mul_div_cancel' (dvd_mul_of_dvd_right hrL Nn)]

/-- Integral approximations: rows `m` over the `B_λ` with `|Q_λ b - m| ≤ ρ₀`. -/
theorem exists_int_approx (G : ProdModule Fq Kb) {ι : Type} [Fintype ι]
    (blk : ι → Fin G.cd.ℓ) (b : ∀ l, G.Idx (blk l) → Einf G (blk l)) :
    ∃ ρ0 : ℝ, 0 < ρ0 ∧ ∀ (Nn L : ℕ), ∃ m : ∀ l, G.Idx (blk l) → G.E (blk l),
      (∀ l i, m l i ∈ intE G (blk l)) ∧
      ∀ l i, ‖coeE G (Sec5BHPos.QEH G (blk l) Nn L) * b l i - coeE G (m l i)‖ ≤ ρ0 := by
  classical
  have h := fun lam => Sec5.approx_proof G lam
  choose ρ hρ happ using h
  refine ⟨1 + ∑ lam, ρ lam,
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun lam _ => (hρ lam).le),
    fun Nn L => ?_⟩
  have hc := fun (l : ι) (i : G.Idx (blk l)) =>
    happ (blk l) (coeE G (Sec5BHPos.QEH G (blk l) Nn L) * b l i)
  choose m hm hmb using hc
  refine ⟨m, hm, fun l i => (hmb l i).trans ?_⟩
  have : ρ (blk l) ≤ ∑ lam, ρ lam :=
    Finset.single_le_sum (fun lam _ => (hρ lam).le) (Finset.mem_univ _)
  linarith


/-- **Height of an integral approximation**: for `|Q_λ b - m| ≤ ρ₀` with `m` over `B_λ`,
`ĥ(f_m(y)) ≤ |Q_λ|^{r} ‖b‖_y^{r} + K ρ₀^{r} ĥ(y)` (Lipschitz estimate for row heights). -/
theorem canHeight_approx_le (G : ProdModule Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    {lam : Fin G.cd.ℓ} (b : G.Idx lam → Einf G lam) (m : G.Idx lam → G.E lam)
    (hm : ∀ i, m i ∈ intE G lam) (Nn L : ℕ) (hrL : (G.cd.ψ lam).r ∣ L) (ρ0 : ℝ) (hρ0 : 0 ≤ ρ0)
    (hmb : ∀ i, ‖coeE G (Sec5BHPos.QEH G lam Nn L) * b i - coeE G (m i)‖ ≤ ρ0)
    (y : Fin G.n → Kb) :
    ZilberPink.Infra.FFHeight.canHeight (G.cd.ψ lam) (rowEvalB G G.cd.cls (fun i => (m i : Kb)) y)
      ≤ (Fintype.card Fq : ℝ) ^ (Nn * L) * rowHtInf G lam b y +
        ρ0 ^ (G.cd.ψ lam).r * hhat G y := by
  classical
  set Q := Sec5BHPos.QEH G lam Nn L with hQdef
  set a : Polynomial Fq := Polynomial.X ^ (Nn * L / (G.cd.ψ lam).r) with ha
  set r := (G.cd.ψ lam).r with hr
  set W : ℝ := (Fintype.card Fq : ℝ) ^ (Nn * L) with hW
  have hq1 : (1 : ℝ) ≤ Fintype.card Fq := by exact_mod_cast Fintype.card_pos
  have hQK : ((Q : G.E lam) : Kb) = polyToK a := rfl
  have ha0 : a ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  have hQK0 : polyToK (Fq := Fq) (Kb := Kb) a ≠ 0 := by
    simp only [polyToK, RingHom.coe_comp, Function.comp_apply, map_ne_zero_iff _
      (algebraMap (RatFunc Fq) Kb).injective]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).2 ha0
  have hQ0 : Q ≠ 0 := fun h => hQK0 (by rw [← hQK, h]; rfl)
  set c : G.Idx lam → G.E lam := fun i => m i / Q with hc
  have hcK : ∀ i, polyToK a * ((c i : G.E lam) : Kb) = (m i : Kb) := by
    intro i
    rw [hc, IntermediateField.coe_div, hQK]
    field_simp
  have hend : ∀ i, polyToK a * ((c i : G.E lam) : Kb) ∈ endDiffs (G.cd.ψ lam) := fun i => by
    rw [hcK]; exact hmax lam _ (m i).2 (hm i)
  have hE := Hnorm.rowHtE_eq G hG hmax c a ha0 hend y
  have hfun : (fun j => polyToK a * ((c j : G.E lam) : Kb)) = fun j => (m j : Kb) :=
    funext hcK
  rw [hfun, absApow_QEH G lam Nn L hrL] at hE
  have hWpos : 0 < W := by positivity
  have hcan : ZilberPink.Infra.FFHeight.canHeight (G.cd.ψ lam)
      (rowEvalB G G.cd.cls (fun i => (m i : Kb)) y) = W * rowHtE G lam c y := by
    rw [hE, hW]; field_simp
  have hlip := RowHt.rowHt_lipschitz G hG hmax lam b c y
  have hnr : ‖b - fun i => coeE G (c i)‖ = rowNorm G (fun i => b i - coeE G (c i)) :=
    (CurveHeight.rowNorm_eq_norm G lam _).symm
  rw [hnr] at hlip
  have hl := abs_le.1 hlip
  -- `|b - c| ≤ ρ₀ / |Q|`
  have hQn : ‖coeE G Q‖ = (Fintype.card Fq : ℝ) ^ (Nn * L / r) := norm_coeE_QEH G lam Nn L
  have hQpos : 0 < ‖coeE G Q‖ := by rw [hQn]; positivity
  have hent : ∀ i, ‖b i - coeE G (c i)‖ ≤ ρ0 / ‖coeE G Q‖ := by
    intro i
    rw [le_div_iff₀ hQpos, mul_comm, ← norm_mul, mul_sub]
    have : coeE G Q * coeE G (c i) = coeE G (m i) := by
      rw [← Hnorm.coeE_mul', hc, mul_div_cancel₀ _ hQ0]
    rw [this]
    exact hmb i
  have hrow : rowNorm G (fun i => b i - coeE G (c i)) ≤ ρ0 / ‖coeE G Q‖ := by
    unfold rowNorm
    by_cases hne : Nonempty (G.Idx lam)
    · exact ciSup_le hent
    · rw [not_nonempty_iff] at hne
      rw [Real.iSup_of_isEmpty]; positivity
  have hrow0 : 0 ≤ rowNorm G (fun i => b i - coeE G (c i)) :=
    Real.iSup_nonneg fun _ => norm_nonneg _
  have hpow : rowNorm G (fun i => b i - coeE G (c i)) ^ r ≤ ρ0 ^ r / W := by
    calc rowNorm G (fun i => b i - coeE G (c i)) ^ r ≤ (ρ0 / ‖coeE G Q‖) ^ r :=
          pow_le_pow_left₀ hrow0 hrow r
      _ = ρ0 ^ r / W := by
          rw [div_pow, hQn, ← pow_mul, Nat.div_mul_cancel (dvd_mul_of_dvd_right hrL Nn)]
  have hh0 : 0 ≤ hhat G y := ZilberPink.Infra.FFHeight.canHeightProd_nonneg _ _
  rw [hcan]
  have h2 : rowHtE G lam c y ≤ rowHtInf G lam b y + ρ0 ^ r / W * hhat G y := by
    have := mul_le_mul_of_nonneg_right hpow hh0
    linarith
  have h3 : W * (ρ0 ^ r / W * hhat G y) = ρ0 ^ r * hhat G y := by
    field_simp
  calc W * rowHtE G lam c y ≤ W * (rowHtInf G lam b y + ρ0 ^ r / W * hhat G y) :=
        mul_le_mul_of_nonneg_left h2 hWpos.le
    _ = W * rowHtInf G lam b y + ρ0 ^ r * hhat G y := by rw [mul_add, h3]


omit [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem QEH_ne_zero (G : ProdModule Fq Kb) (lam : Fin G.cd.ℓ) (Nn L : ℕ) :
    Sec5BHPos.QEH G lam Nn L ≠ 0 := by
  intro h
  have h1 := congrArg (fun x : G.E lam => (x : Kb)) h
  simp only [ZeroMemClass.coe_zero] at h1
  have ha0 : (Polynomial.X ^ (Nn * L / (G.cd.ψ lam).r) : Polynomial Fq) ≠ 0 :=
    pow_ne_zero _ Polynomial.X_ne_zero
  have : polyToK (Fq := Fq) (Kb := Kb) (Polynomial.X ^ (Nn * L / (G.cd.ψ lam).r)) ≠ 0 := by
    simp only [polyToK, RingHom.coe_comp, Function.comp_apply, map_ne_zero_iff _
      (algebraMap (RatFunc Fq) Kb).injective]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).2 ha0
  exact this h1

/-- `|b - m / Q| ≤ ρ₀ / |Q|` from `|Q b - m| ≤ ρ₀`. -/
theorem norm_sub_div_le (G : ProdModule Fq Kb) {lam : Fin G.cd.ℓ} (bi : Einf G lam)
    (mi Q : G.E lam) (hQ : Q ≠ 0) (hQpos : 0 < ‖coeE G Q‖) (ρ0 : ℝ)
    (h : ‖coeE G Q * bi - coeE G mi‖ ≤ ρ0) :
    ‖bi - coeE G (mi / Q)‖ ≤ ρ0 / ‖coeE G Q‖ := by
  rw [le_div_iff₀ hQpos, mul_comm, ← norm_mul, mul_sub]
  have : coeE G Q * coeE G (mi / Q) = coeE G mi := by
    rw [← Hnorm.coeE_mul', mul_div_cancel₀ _ hQ]
  rw [this]
  exact h

/-- **Degree of an integral approximation**: `deg f_m ≤ |Q_λ|^{r} (B + ρ₀ + 1)^{r}` when
`|b_i| ≤ B` and `|Q_λ b - m| ≤ ρ₀`. -/
theorem totalDegree_approx_le (G : ProdModule Fq Kb) (hmax : HasMaxOrders G)
    {lam : Fin G.cd.ℓ} (b : G.Idx lam → Einf G lam) (m : G.Idx lam → G.E lam)
    (hm : ∀ i, m i ∈ intE G lam) (Nn L : ℕ) (hrL : (G.cd.ψ lam).r ∣ L) (ρ0 : ℝ) (hρ0 : 0 ≤ ρ0)
    (hmb : ∀ i, ‖coeE G (Sec5BHPos.QEH G lam Nn L) * b i - coeE G (m i)‖ ≤ ρ0)
    (Bb : ℝ) (hB0 : 0 ≤ Bb) (hBb : ∀ i, ‖b i‖ ≤ Bb) :
    ((rowPolyB G G.cd.cls (fun i => (m i : Kb))).totalDegree : ℝ) ≤
      (Fintype.card Fq : ℝ) ^ (Nn * L) * (Bb + ρ0 + 1) ^ (G.cd.ψ lam).r := by
  set Q := Sec5BHPos.QEH G lam Nn L
  have hQn : ‖coeE G Q‖ = (Fintype.card Fq : ℝ) ^ (Nn * L / (G.cd.ψ lam).r) :=
    norm_coeE_QEH G lam Nn L
  have hq1 : (1 : ℝ) ≤ Fintype.card Fq := by exact_mod_cast Fintype.card_pos
  have hQ1 : 1 ≤ ‖coeE G Q‖ := by rw [hQn]; exact one_le_pow₀ hq1
  refine Sec5.totalDegree_rowPolyB_le_of_abs G G.cd.cls _ (fun i => hmax lam _ (m i).2 (hm i))
    (mul_nonneg (by positivity) (pow_nonneg (by linarith) _)) (fun i => ?_)
  have h1 : absE (G.E lam) ((m i : G.E lam) : Kb) ≤ ‖coeE G Q‖ * (Bb + ρ0 + 1) := by
    rw [← Sec5.norm_coeE]
    have h2 : ‖coeE G (m i)‖ ≤ ‖coeE G Q * b i‖ + ρ0 := by
      have := norm_sub_le (coeE G Q * b i) (coeE G Q * b i - coeE G (m i))
      rw [sub_sub_cancel] at this
      linarith [hmb i]
    rw [norm_mul] at h2
    have h3 : ‖coeE G Q‖ * ‖b i‖ ≤ ‖coeE G Q‖ * Bb :=
      mul_le_mul_of_nonneg_left (hBb i) (norm_nonneg _)
    nlinarith
  calc absE (G.E lam) ((m i : G.E lam) : Kb) ^ (G.cd.ψ lam).r
      ≤ (‖coeE G Q‖ * (Bb + ρ0 + 1)) ^ (G.cd.ψ lam).r :=
        pow_le_pow_left₀ (absE_nonneg _ _) h1 _
    _ = (Fintype.card Fq : ℝ) ^ (Nn * L) * (Bb + ρ0 + 1) ^ (G.cd.ψ lam).r := by
        rw [mul_pow, hQn, ← pow_mul, Nat.div_mul_cancel (dvd_mul_of_dvd_right hrL Nn)]

/-- **`δ_D(m_N / Q) → δ_D(b)`**: for integral approximations `m_N` of `Q_N b`,
`δ_D(m_N / Q_N) > δ_D(b) / 2` for large `N`. -/
theorem deltaE_approx_eventually (G : ProdModule Fq Kb) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (D : Set (Fin G.n → Kb)) (hD : IsIrred D) (hd : 1 ≤ vdim D)
    {ι : Type} [Fintype ι] (hι : Fintype.card ι = vdim D) (blk : ι → Fin G.cd.ℓ)
    (b : ∀ l, G.Idx (blk l) → Einf G (blk l))
    (hδ : 0 < deltaExt G G.cd.cls D blk b) (L : ℕ) (hL : ∀ lam, (G.cd.ψ lam).r ∣ L) (hL0 : 0 < L)
    (ρ0 : ℝ) (m : ℕ → ∀ l, G.Idx (blk l) → G.E (blk l))
    (hmb : ∀ Nn l i, ‖coeE G (Sec5BHPos.QEH G (blk l) Nn L) * b l i - coeE G (m Nn l i)‖ ≤ ρ0) :
    ∀ᶠ Nn in Filter.atTop, deltaExt G G.cd.cls D blk b / 2 <
      deltaE G G.cd.cls D blk (fun l i => m Nn l i / Sec5BHPos.QEH G (blk l) Nn L) := by
  have hcont := Sec5.continuity_proof G hG hmax D hD hd hι blk
  have hq1 : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
  have hconv : Tendsto (fun Nn => coeRows G G.cd.cls blk
      (fun l i => m Nn l i / Sec5BHPos.QEH G (blk l) Nn L)) atTop (𝓝 b) := by
    refine tendsto_pi_nhds.2 fun l => tendsto_pi_nhds.2 fun i => ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbd : ∀ Nn : ℕ, ‖coeRows G G.cd.cls blk
        (fun l i => m Nn l i / Sec5BHPos.QEH G (blk l) Nn L) l i - b l i‖ ≤
          ρ0 * ((Fintype.card Fq : ℝ)⁻¹) ^ Nn := by
      intro Nn
      rw [norm_sub_rev]
      refine (norm_sub_div_le G (b l i) (m Nn l i) _ (QEH_ne_zero G (blk l) Nn L)
        (by rw [norm_coeE_QEH]; positivity) ρ0 (hmb Nn l i)).trans ?_
      rw [norm_coeE_QEH, inv_pow, ← div_eq_mul_inv]
      have hρ : 0 ≤ ρ0 := (norm_nonneg _).trans (hmb Nn l i)
      refine div_le_div_of_nonneg_left hρ (by positivity) (pow_le_pow_right₀ hq1.le ?_)
      obtain ⟨k, hk⟩ := hL (blk l)
      have hr := (G.cd.ψ (blk l)).r_pos
      have hk0 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · rw [h, mul_zero] at hk; omega
        · exact h
      rw [hk, ← mul_assoc, mul_comm Nn, mul_assoc, Nat.mul_div_cancel_left _ hr]
      nlinarith
    refine squeeze_zero (fun _ => norm_nonneg _) hbd ?_
    rw [← mul_zero ρ0]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hq1)).const_mul ρ0
  have h := (hcont.2.1.tendsto b).comp hconv
  have h' : Tendsto (fun Nn => deltaE G G.cd.cls D blk
      (fun l i => m Nn l i / Sec5BHPos.QEH G (blk l) Nn L)) atTop
      (𝓝 (deltaExt G G.cd.cls D blk b)) := by
    refine h.congr fun Nn => ?_
    exact hcont.2.2.1 _
  exact (tendsto_order.1 h').1 _ (by linarith)


theorem hhat_sub_le (G : ProdModule Fq Kb) (a b : Fin G.n → Kb) :
    hhat G (a - b) ≤ hhat G a + hhat G b := by
  have h1 := ZilberPink.Infra.FFHeight.canHeightProd_add_le G.φ a (-b)
  rw [← sub_eq_add_neg] at h1
  have h2 : ZilberPink.Infra.FFHeight.canHeightProd G.φ (-b) =
      ZilberPink.Infra.FFHeight.canHeightProd G.φ b := by
    unfold ZilberPink.Infra.FFHeight.canHeightProd
    simp [ZilberPink.Infra.FFHeight.canHeight_neg]
  change ZilberPink.Infra.FFHeight.canHeightProd G.φ (a - b) ≤
    ZilberPink.Infra.FFHeight.canHeightProd G.φ a + ZilberPink.Infra.FFHeight.canHeightProd G.φ b
  rw [← h2]; exact h1

/-- `N h_{proj}(y) ≥ ∑_k h(y_k)`. -/
theorem sum_stdHeight_le_projHeight {N : ℕ} (y : Fin N → Kb) :
    ∑ k, ZilberPink.Infra.FFHeight.stdHeight Fq Kb (y k) ≤ N * projHeight Fq y := by
  have := Finset.sum_le_sum (s := Finset.univ) fun k (_ : k ∈ Finset.univ) =>
    Sec5BHPos.stdHeight_le_projHeight (Fq := Fq) y k
  simpa using this

/-- **Heights of `z_i` and `z'_i` are comparable to `M_i`** (manuscript l. 405: "`ĥ(z'_i) = ĥ(z_i)`
is comparable to `M_i` by Lemma `curveheight` applied to `π|_{C_0}`, a nonconstant map of curves").
Route: `M_i = ĥ(x_i)`, `x_i = (y_i, γ)`; Weil height machine on the curve `C_0` for the nonconstant
map `π|_{C_0}` (proof of `lem:curveheight`); `ĥ = h + O(1)` on `G'` and `h(σ z) = h(z)` (so the
statement for `z'` holds although `G'` need not be defined over `K`). -/
theorem hhat_bounds (G : ProdModule Fq Kb) (p : ℕ) [Fact p.Prime] [CharP Kb p] (w : ℕ)
    {Ki : Type z} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
    [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]
    (qQ : Fin G.n → Bool) (γ : Fin G.n → Kb) (Cv : Set (Fin G.n → Kb))
    (K : IntermediateField (RatFunc Fq) Kb) (U : Ultrafilter ℕ) (M : ℕ → ℝ)
    (x : ℕ → Fin G.n → Kb) (S : Fin G.cd.ℓ → ℕ) (hbd : BDSetting G qQ γ Cv K U M x S)
    (xs : (Σ lam, Fin (S lam)) → ℕ → Kb)
    (G' : ProdModule Fq Kb) (π : Fin G'.n → MvPolynomial (Fin G.n) Kb)
    (blk' : (Σ lam, Fin (S lam)) → Fin G'.cd.ℓ) (A' : ∀ l, G'.Idx (blk' l) → Einf G' (blk' l))
    (hQ : IsQuotData G p w U M Ki qQ Cv K x S xs G' π blk' A')
    (σ : ℕ → (Kb ≃ₐ[K] Kb)) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ i in (U : Filter ℕ),
      (c₁ * M i ≤ hhat G' (polyMap π Kb (x i)) ∧ hhat G' (polyMap π Kb (x i)) ≤ c₂ * M i) ∧
      (c₁ * M i ≤ hhat G' (polyMap π Kb (fun j => σ i (x i j))) ∧
        hhat G' (polyMap π Kb (fun j => σ i (x i j))) ≤ c₂ * M i) := by
  classical
  have hU := hbd.ultra
  have hMU : Tendsto M (U : Filter ℕ) atTop :=
    hU.2.2.mono_left (hU.1.trans Nat.cofinite_eq_atTop.le)
  have hxC : ∀ i, x i ∈ Cv := fun i => (hbd.opt i).2.1 rfl
  obtain ⟨j, A₁, B₁, A₂, B₂, A₃, B₃, D, hA₁, hA₂, hA₃, hcmp⟩ :=
    quot_point_cmp G G' Cv hbd.nf.2.2.1 hbd.nf.2.2.2.1 π hQ.2.2.2.2.2.2.2.2.2.1
  have key : ∀ (a : ℕ → ℝ) (y : ℕ → Fin G.n → Kb), (∀ i, y i ∈ Cv) →
      (∀ i, hS (y i j) = hS (x i j)) → (∀ i, a i = hhat G' (polyMap π Kb (y i))) →
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ i in (U : Filter ℕ), c₁ * M i ≤ a i ∧ a i ≤ c₂ * M i := by
    intro a y hy hyj ha
    refine RigidHeights.cmp_eventually hMU hA₂ (mul_pos hA₁ hA₃)
      (B := A₂ * D + B₂) (B' := A₁ * B₃ + B₁) (Eventually.of_forall fun i => ?_)
      (Eventually.of_forall fun i => ?_)
    · obtain ⟨c1, -, -, -⟩ := hcmp (y i) (hy i)
      obtain ⟨-, -, c3, -⟩ := hcmp (x i) (hxC i)
      rw [ha, hbd.height i]
      rw [hyj] at c1
      nlinarith
    · obtain ⟨-, c2, -, -⟩ := hcmp (y i) (hy i)
      obtain ⟨-, -, -, c4⟩ := hcmp (x i) (hxC i)
      rw [ha, hbd.height i]
      rw [hyj] at c2
      nlinarith
  obtain ⟨c₁, c₂, hc₁, hc₂, hev⟩ := key _ x hxC (fun _ => rfl) (fun _ => rfl)
  obtain ⟨d₁, d₂, hd₁, hd₂, hev'⟩ := key _ (fun i j => σ i (x i j))
    (fun i => galois_mem_of_definedOver K hbd.defC (σ i) (hxC i))
    (fun i => Indep.stdHeight_galois ((σ i).restrictScalars (RatFunc Fq)) (x i j))
    (fun _ => rfl)
  refine ⟨min c₁ d₁, max c₂ d₂, lt_min hc₁ hd₁, lt_max_of_lt_left hc₂, ?_⟩
  have hMpos := hU.2.1
  filter_upwards [hev, hev'] with i h1 h2
  have hm := hMpos i
  refine ⟨⟨le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hm.le) h1.1,
    le_trans h1.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) hm.le)⟩,
    ⟨le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hm.le) h2.1,
    le_trans h2.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) hm.le)⟩⟩

/-- The partial sums are additive in the argument. -/
theorem truncApply_sub_right {𝒦 : Type*} [Field 𝒦] {s : RingAut 𝒦} (R : SkewLaurent s) (N : ℕ)
    (a b : 𝒦) : truncApply R N (a - b) = truncApply R N a - truncApply R N b := by
  unfold truncApply
  simp only [map_sub, mul_sub, Finset.sum_sub_distrib]

/-- **`A'[w] = 0`** (manuscript l. 403, "By Lemma `quotient`, `A'[w] = 0`"): subtract
`A'[σ z] = u` and `A'[z] = u` (`IsQuotData`, last conjunct, for `σ` and for `σ = 1`). -/
theorem rowEq_diff (G : ProdModule Fq Kb) (p : ℕ) [Fact p.Prime] [CharP Kb p] (w : ℕ)
    {Ki : Type z} [NormedField Ki] [Algebra Kb Ki]
    (qQ : Fin G.n → Bool) (Cv : Set (Fin G.n → Kb))
    (K : IntermediateField (RatFunc Fq) Kb) (U : Ultrafilter ℕ) (M : ℕ → ℝ) (hM : ∀ i, 0 < M i)
    (x : ℕ → Fin G.n → Kb) (S : Fin G.cd.ℓ → ℕ)
    (xs : (Σ lam, Fin (S lam)) → ℕ → Kb)
    (G' : ProdModule Fq Kb) (π : Fin G'.n → MvPolynomial (Fin G.n) Kb)
    (blk' : (Σ lam, Fin (S lam)) → Fin G'.cd.ℓ) (A' : ∀ l, G'.Idx (blk' l) → Einf G' (blk' l))
    (hQ : IsQuotData G p w U M Ki qQ Cv K x S xs G' π blk' A')
    (σ : ℕ → (Kb ≃ₐ[K] Kb)) (l : Σ lam, Fin (S lam)) :
    IsZeroInCompl (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U (rowLL p w U G' (A' l))
      (uPt U G' (fun i => polyMap π Kb (fun j => σ i (x i j)) - polyMap π Kb (x i))) := by
  have h1 := hQ.2.2.2.2.2.2.2.2.2.2.2.2.2 σ l
  have h0 := hQ.2.2.2.2.2.2.2.2.2.2.2.2.2 (fun _ => AlgEquiv.refl) l
  unfold RowEqU IsZeroInCompl at h1 h0
  unfold IsZeroInCompl
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
    Finset.sum_singleton, AlgEquiv.coe_refl, id] at h1 h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using h1.add h0) (fun _ => zero_le) (fun N => ?_)
  refine le_trans (le_of_eq ?_) (Sec9StabilizerAux.frakH_sub_le (Fq := Fq) U M hM _ _)
  congr 1
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← truncApply_sub_right]
  congr 1


/-- The final inequality of the case `B = C' × C'` (pure arithmetic). -/
theorem surface_final_arith {n κ W c₁ c₂ R0 Cψ cZ CG M A ε coef S : ℝ} (hn1 : 1 ≤ n)
    (hκW : 0 ≤ κ * W) (hM : 0 < M) (hineq : coef * A - cZ ≤ S)
    (hsum : S ≤ 2 * (W * (ε * M) + R0 * (2 * c₂ * M) + Cψ))
    (hb : κ * W * A ≤ coef * A) (hA : 2 * (c₁ * M) - 2 * CG ≤ (n + n) * A)
    (hnε : n * (2 * (W * (ε * M))) = κ * W * c₁ * M / 2)
    (hNW : (1 + 4 * R0 * c₂) * (2 * n) ≤ W * (κ * c₁))
    (hbig : n * |cZ| + 2 * n * Cψ + κ * W * |CG| < M) : False := by
  have h1 : κ * W * A ≤ S + cZ := by linarith
  have h2 : n * (κ * W * A) ≤ n * (S + cZ) := mul_le_mul_of_nonneg_left h1 (by linarith)
  have h3 : n * (S + cZ) ≤ n * (2 * (W * (ε * M) + R0 * (2 * c₂ * M) + Cψ) + cZ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h4 : κ * W * (c₁ * M - CG) ≤ κ * W * (n * A) :=
    mul_le_mul_of_nonneg_left (by linarith) hκW
  have h5 : n * cZ ≤ n * |cZ| := mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)
  have h6 : κ * W * CG ≤ κ * W * |CG| := mul_le_mul_of_nonneg_left (le_abs_self _) hκW
  -- `M (κ W c₁ / 2 - 4 n R0 c₂) ≤ big`
  have h7 : M * (κ * W * c₁ / 2 - 4 * n * R0 * c₂) ≤ n * |cZ| + 2 * n * Cψ + κ * W * |CG| := by
    linarith
  have h8 : n ≤ κ * W * c₁ / 2 - 4 * n * R0 * c₂ := by linarith
  have h9 : M * n ≤ M * (κ * W * c₁ / 2 - 4 * n * R0 * c₂) := mul_le_mul_of_nonneg_left h8 hM.le
  have h10 : M ≤ M * n := le_mul_of_one_le_right hM.le hn1
  linarith

set_option maxHeartbeats 1000000 in
/-- **Case `B = C' × C'` of `prop:rigid`** (manuscript l. 407-412). If the pairs `(z_i, z'_i)` are
`𝒰`-generic in the surface `X = C' × C'`, there is a contradiction.
Route: rows `b_1, b_2` of `A'` with `δ_{D_{C'}}(b_1, b_2) > 0` (`DiffposStmt`); on `X ⊆ J' × J'`
put `b̃ = (-b, b)`, so `f_{b̃} = f_b ∘ μ` and `δ_X(b̃_1, b̃_2) = deg μ · δ_{D_{C'}}(b_1, b_2) > 0`
(`Sec5.twoineq_proof` (b) / `TwoIneqB.twoineq_b_proof`); integral approximations `m_{N,l}` of
`Q_λ b_l` (`Sec5.approx_proof`, `Sec5.approxrel_proof`); the height inequality [LD, Prop 5.6]
(`Sec5OneTupleProof`, `Headline.onetupleHyp_holds`) on the surface `X`, with `H_Siu2`
(adapt `SiuHyp.siu_of_H_Siu` to `vdim X = 2`); `‖b_l‖_{w_i}^{r} = o(M_i)` from `hA0` and eq:hnorm
(`rowHt_eq_frakH`, D-LIMIT); `ĥ(w_i) ≤ ĥ(z_i) + ĥ(z'_i)`; contradiction for large `N`. -/
theorem surface_case (hdp : DiffposStmt.{v, w, z} Fq Kb)
    {Ki : Type z} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
    [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]
    (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hSiu : H_Siu2 Kb)
    (p : ℕ) [Fact p.Prime] [CharP Kb p] [PerfectRing Kb p] (w : ℕ)
    (hq : Fintype.card Fq = p ^ w) (U : Ultrafilter ℕ) (M : ℕ → ℝ)
    (hU : UltraSetting U M)
    (G' : ProdModule Fq Kb) (hG' : IsNormalized G') (hmax' : HasMaxOrders G')
    (C' : Set (Fin G'.n → Kb)) (hC' : IsIrred C') (hd : varDim C' = 1)
    (hJ : ∀ R : G'.RelSys, R.IsClosureOf Kb C' → R.specialSet Kb = Set.univ)
    (hD2 : varDim (diffVar C') = 2) {ι : Type} [Fintype ι] (h2 : 2 ≤ Fintype.card ι)
    (blk' : ι → Fin G'.cd.ℓ) (A' : ∀ l, G'.Idx (blk' l) → Einf G' (blk' l))
    (hrank : LinearIndependent Ki (fun l => iotaRow G' Ki (A' l)))
    (hker : ∀ R : G'.RelSys,
      (∀ v ∈ R.lieSet (C := Ki), ∀ l, ∑ j, iotaRow G' Ki (A' l) j * v j = 0) → R.dim = 0)
    (zs zs' : ℕ → Fin G'.n → Kb) (hz : ∀ i, zs i ∈ C') (hz' : ∀ i, zs' i ∈ C')
    (hht : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ i in (U : Filter ℕ),
      (c₁ * M i ≤ hhat G' (zs i) ∧ hhat G' (zs i) ≤ c₂ * M i) ∧
      (c₁ * M i ≤ hhat G' (zs' i) ∧ hhat G' (zs' i) ≤ c₂ * M i))
    (hA0 : ∀ l, IsZeroInCompl (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U
      (rowLL p w U G' (A' l)) (uPt U G' (fun i => zs' i - zs i)))
    (hgen : genCl U (fun i => Sum.elim (zs i) (zs' i)) = WeakZilberPink.DimCoset.prodPts C' C') :
    False := by
  classical
  obtain ⟨c₁, c₂, hc₁, hc₂, hht⟩ := hht
  have hMU : Tendsto M (U : Filter ℕ) atTop :=
    hU.2.2.mono_left (hU.1.trans Nat.cofinite_eq_atTop.le)
  set ws : ℕ → Fin G'.n → Kb := fun i => zs' i - zs i with hws
  have hq1 : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
  -- `n ≥ 1`
  have hn1 : 1 ≤ G'.n := by
    by_contra h0
    have hn0 : G'.n = 0 := by omega
    obtain ⟨i, hi⟩ := hht.exists
    have : hhat G' (zs i) = 0 := by
      show ZilberPink.Infra.FFHeight.canHeightProd G'.φ (zs i) = 0
      unfold ZilberPink.Infra.FFHeight.canHeightProd
      exact Finset.sum_eq_zero fun k _ => absurd k.2 (by omega)
    have hpos := mul_pos hc₁ (hU.2.1 i)
    have h3 := hi.1.1
    rw [this] at h3
    linarith
  -- the surface `X = C' × C'`
  set X := prodSetC C' with hXdef
  have hXgen : genCl U (pairSeq zs zs') = X := genCl_pairSeq hC' hz hz' hgen
  have hXirr : IsIrred X := hXgen ▸ isIrred_genCl U _
  have hXv : vdim X = 2 := by
    have h1 := Sec5BH.varDim_eq_vdim hXirr
    rw [varDim_prodSetC hC' hd hz hz' hgen] at h1
    exact_mod_cast h1.symm
  haveI : Fact (vanishingIdeal Kb X).IsPrime := ⟨hXirr.2⟩
  have hgenZ : ∀ Z : Set (Fin (G'.n + G'.n) → Kb), IsZarClosed Z → ¬ X ⊆ Z →
      ∀ᶠ i in (U : Filter ℕ), pairSeq zs zs' i ∉ Z := by
    intro Z hZ hXZ
    rcases Ultrafilter.eventually_or.1
      (Eventually.of_forall fun i => em (pairSeq zs zs' i ∈ Z)) with h | h
    · exact absurd (hXgen ▸ genCl_subset hZ h) hXZ
    · exact h
  have hμP : ∀ i, WeakZilberPink.polyMap (diffSubstC G'.n) (pairSeq zs zs' i) = ws i := by
    intro i; funext k
    simp only [WeakZilberPink.polyMap, diffSubstC, map_sub, eval_X, pairSeq, Fin.append_left,
      Fin.append_right, hws, Pi.sub_apply]
  -- `D_{C'} = closure μ(X)`
  have hD : Sec5.TwoIneqB.imgVar X (diffSubstC G'.n) = diffVar C' := imgVar_prodSetC C'
  have hDirr : IsIrred (diffVar C') := by
    rw [← hD]
    exact ⟨⟨_, rfl⟩, Sec5.TwoIneqB.isPrime_imgVar X (diffSubstC G'.n)⟩
  have hDv : vdim (diffVar C') = 2 := by
    have h1 := Sec5BH.varDim_eq_vdim hDirr
    rw [hD2] at h1
    exact_mod_cast h1.symm
  have hμpos : 0 < genDeg X (diffSubstC G'.n) :=
    RigidGenDeg.genDeg_pos_of_vdim X hXirr _ (by rw [hD, hDv, hXv])
  -- the two rows of `lem:diffpos`
  obtain ⟨I, hI2, hδ⟩ := hdp hP hT G' hG' hmax' C' hC' hd hJ hD2 h2 blk' A' hrank hker
  set blkI : I → Fin G'.cd.ℓ := fun l => blk' l.1 with hblkI
  set bI : ∀ l : I, G'.Idx (blkI l) → Einf G' (blkI l) := fun l => A' l.1 with hbI
  set δ₀ := deltaExt G' G'.cd.cls (diffVar C') blkI bI with hδ₀
  have hIc : Fintype.card I = vdim (diffVar C') := by rw [hDv]; simpa using hI2
  -- integral approximations
  set L := Finset.univ.lcm fun mu : Fin G'.cd.ℓ => (G'.cd.ψ mu).r with hLdef
  have hL : ∀ lam, (G'.cd.ψ lam).r ∣ L := fun lam => Finset.dvd_lcm (Finset.mem_univ _)
  have hL0 : 0 < L := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [hLdef, Finset.lcm_eq_zero_iff] at h0
    obtain ⟨mu, -, hmu⟩ := h0
    exact (G'.cd.ψ mu).r_pos.ne' hmu
  obtain ⟨ρ0, hρ0, happ⟩ := exists_int_approx G' blkI bI
  choose m hmint hmb using fun Nn => happ Nn L
  have hev := deltaE_approx_eventually G' hG' hmax' (diffVar C') hDirr (by omega) hIc blkI bI hδ
    L hL hL0 ρ0 m hmb
  -- constants
  set Bb : ℝ := ∑ l : I, ∑ i, ‖bI l i‖ with hBb
  have hBb0 : 0 ≤ Bb := Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ => norm_nonneg _
  have hBbi : ∀ l i, ‖bI l i‖ ≤ Bb := fun l i =>
    (Finset.single_le_sum (f := fun i => ‖bI l i‖) (fun i _ => norm_nonneg _)
      (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun l => ∑ i, ‖bI l i‖)
        (fun l _ => Finset.sum_nonneg fun i _ => norm_nonneg _) (Finset.mem_univ l))
  set Cb : ℝ := 1 + ∑ lam : Fin G'.cd.ℓ, (Bb + ρ0 + 1) ^ (G'.cd.ψ lam).r with hCb
  have hCb1 : 1 ≤ Cb := by
    have : 0 ≤ ∑ lam : Fin G'.cd.ℓ, (Bb + ρ0 + 1) ^ (G'.cd.ψ lam).r :=
      Finset.sum_nonneg fun lam _ => pow_nonneg (by linarith) _
    linarith
  have hCbl : ∀ lam, (Bb + ρ0 + 1) ^ (G'.cd.ψ lam).r ≤ Cb := fun lam => by
    have := Finset.single_le_sum (f := fun lam : Fin G'.cd.ℓ => (Bb + ρ0 + 1) ^ (G'.cd.ψ lam).r)
      (fun lam _ => pow_nonneg (by linarith) _) (Finset.mem_univ lam)
    linarith
  set R0 : ℝ := ∑ lam : Fin G'.cd.ℓ, ρ0 ^ (G'.cd.ψ lam).r with hR0
  have hR0l : ∀ lam, ρ0 ^ (G'.cd.ψ lam).r ≤ R0 := fun lam =>
    Finset.single_le_sum (f := fun lam : Fin G'.cd.ℓ => ρ0 ^ (G'.cd.ψ lam).r)
      (fun lam _ => pow_nonneg hρ0.le _) (Finset.mem_univ lam)
  have hR00 : 0 ≤ R0 := Finset.sum_nonneg fun lam _ => pow_nonneg hρ0.le _
  have hCψ := fun lam : Fin G'.cd.ℓ =>
    ZilberPink.Infra.FFHeight.exists_abs_canHeight_sub_stdHeight_le (G'.cd.ψ lam)
  choose Cl hCl using hCψ
  set Cψ : ℝ := ∑ lam, |Cl lam| with hCψdef
  have hCψl : ∀ lam, Cl lam ≤ Cψ := fun lam =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun lam => |Cl lam|)
      (fun lam _ => abs_nonneg _) (Finset.mem_univ lam))
  obtain ⟨CG, hCG⟩ := ZilberPink.Infra.FFHeight.exists_abs_canHeightProd_sub_le G'.φ
  set δX : ℝ := ((DenisAxSchanuel.Var.degIrr X).toNat : ℝ) with hδX
  have hδX1 : 1 ≤ δX := ZilberPink.Infra.Bezout.one_le_toNat_degIrr
    ((ZilberPinkLowDim.Infra.KerComponents.isIrred_iff_isIrredOver X).1 hXirr)
  set κ : ℝ := δ₀ / (16 * δX * Cb) with hκ
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  -- choose `N`
  have hW : Tendsto (fun Nn : ℕ => (Fintype.card Fq : ℝ) ^ (Nn * L)) atTop atTop := by
    refine tendsto_atTop_mono (fun Nn => pow_le_pow_right₀ hq1.le (Nat.le_mul_of_pos_right Nn hL0)) ?_
    exact tendsto_pow_atTop_atTop_of_one_lt hq1
  obtain ⟨Nn, hNδ, hNW⟩ := (hev.and (hW.eventually_ge_atTop
    ((1 + 4 * R0 * c₂) * (2 * G'.n) / (κ * c₁)))).exists
  set W : ℝ := (Fintype.card Fq : ℝ) ^ (Nn * L) with hWdef
  have hW1 : 1 ≤ W := one_le_pow₀ hq1.le
  -- the polynomials on `X`
  let e2 : Fin (vdim X) ≃ I := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hXv, hIc, hDv])
  set F : Fin (vdim X) → MvPolynomial (Fin (G'.n + G'.n)) Kb := fun j =>
    aeval (diffSubstC G'.n) (rowPolyB G' G'.cd.cls (fun i => (m Nn (e2 j) i : Kb))) with hF
  set wt : Fin (vdim X) → ℕ := fun _ => ⌈W * Cb⌉₊ with hwtdef
  have hwt : ∀ j, (F j).totalDegree ≤ wt j := by
    intro j
    refine (Sec9StabilizerAux.totalDegree_aeval_le_of_le_one _ (fun k => ?_) _).trans ?_
    · refine (totalDegree_sub _ _).trans ?_
      simp [totalDegree_X]
    · have h1 := totalDegree_approx_le G' hmax' (bI (e2 j)) (m Nn (e2 j)) (hmint Nn (e2 j)) Nn L
        (hL _) ρ0 hρ0.le (hmb Nn (e2 j)) Bb hBb0 (hBbi (e2 j))
      have h2 : W * (Bb + ρ0 + 1) ^ (G'.cd.ψ (blkI (e2 j))).r ≤ W * Cb :=
        mul_le_mul_of_nonneg_left (hCbl _) (by positivity)
      exact_mod_cast (Nat.cast_le.1 ((h1.trans h2).trans (Nat.le_ceil _)) :)
  have hwt1 : ∀ j, 1 ≤ wt j := fun j => by
    show 1 ≤ ⌈W * Cb⌉₊
    exact Nat.one_le_iff_ne_zero.2 (by
      rw [Ne, Nat.ceil_eq_zero, not_le]; nlinarith)
  -- `deg F ≥ normDeg ≥ W² δ₀ / 2`
  have hnorm := Sec5BHPos.deltaE_div_QEH G' hG' hmax' (diffVar C') hDirr (by omega) hIc blkI
    (m Nn) (hmint Nn) Nn L W (fun l => absApow_QEH G' _ Nn L (hL _))
  have hF1 : genDeg X F = genDeg (diffVar C')
      (fun j => rowPolyB G' G'.cd.cls (fun i => (m Nn (e2 j) i : Kb))) * genDeg X (diffSubstC G'.n) := by
    rw [hF, Sec5.TwoIneqB.genDeg_aeval_comp, hD]
  have hF2 : genDeg (diffVar C')
      (fun j => rowPolyB G' G'.cd.cls (fun i => (m Nn (e2 j) i : Kb))) =
      normDeg G' G'.cd.cls (diffVar C') blkI (fun l i => (m Nn l i : Kb)) :=
    Sec5BHPos.genDeg_comp_equiv (diffVar C') e2
      (fun l => rowPolyB G' G'.cd.cls (fun i => (m Nn l i : Kb)))
  have hΔlow : W ^ 2 * (δ₀ / 2) ≤ (genDeg X F : ℝ) := by
    have h1 : W ^ 2 * (δ₀ / 2) ≤
        (normDeg G' G'.cd.cls (diffVar C') blkI (fun l i => (m Nn l i : Kb)) : ℝ) := by
      have := hNδ
      rw [hnorm, hIc, hDv, lt_div_iff₀ (by positivity)] at this
      linarith
    rw [hF1, hF2]
    have h3 : (1 : ℝ) ≤ genDeg X (diffSubstC G'.n) := by exact_mod_cast hμpos
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) (normDeg G' G'.cd.cls (diffVar C') blkI
      (fun l i => (m Nn l i : Kb)))]
  have hΔpos : 0 < genDeg X F := by
    have : (0 : ℝ) < genDeg X F := lt_of_lt_of_le (by positivity) hΔlow
    exact_mod_cast this
  obtain ⟨Z, hZ, hXZ, cZ, hcZ⟩ := RigidSiu.surface_height_ineq (Fq := Fq) hSiu C' X rfl hXirr hXv
    (fun j => rowPolyB G' G'.cd.cls (fun i => (m Nn (e2 j) i : Kb))) F
    (fun j => by rw [hF]; rfl) wt hwt hwt1 hΔpos
  -- the coefficient: `deg F / (2 δ_X ∑_j ∏_{i ≠ j} w_i) ≥ κ W`
  set coef : ℝ := (genDeg X F : ℝ) /
    (2 * δX * ∑ j, ∏ i ∈ Finset.univ.erase j, (wt i : ℝ)) with hcoef
  have h1W : ∀ j : Fin (vdim X), ∏ i ∈ Finset.univ.erase j, (wt i : ℝ) = (⌈W * Cb⌉₊ : ℝ) := by
    intro j
    show ∏ i ∈ Finset.univ.erase j, ((⌈W * Cb⌉₊ : ℕ) : ℝ) = _
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin, hXv]
    simp
  have hceil1 : (1 : ℝ) ≤ (⌈W * Cb⌉₊ : ℝ) := by exact_mod_cast hwt1 ⟨0, by omega⟩
  have hWsum : ∑ j, ∏ i ∈ Finset.univ.erase j, (wt i : ℝ) ≤ 4 * W * Cb := by
    rw [Finset.sum_congr rfl fun j _ => h1W j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, hXv, nsmul_eq_mul]
    have h2 : (⌈W * Cb⌉₊ : ℝ) ≤ W * Cb + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h3 : (1 : ℝ) ≤ W * Cb := by nlinarith
    push_cast
    nlinarith
  have hWsum0 : 0 < ∑ j, ∏ i ∈ Finset.univ.erase j, (wt i : ℝ) := by
    have hne : (Finset.univ : Finset (Fin (vdim X))).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact Finset.sum_pos (fun j _ => by rw [h1W j]; linarith) hne
  have hcoefκ : κ * W ≤ coef := by
    rw [hcoef, le_div_iff₀ (by positivity), hκ]
    have h1 : 2 * δX * ∑ j, ∏ i ∈ Finset.univ.erase j, (wt i : ℝ) ≤ 2 * δX * (4 * W * Cb) :=
      mul_le_mul_of_nonneg_left hWsum (by positivity)
    have h2 : δ₀ / (16 * δX * Cb) * W * (2 * δX * (4 * W * Cb)) = W ^ 2 * (δ₀ / 2) := by
      field_simp; ring
    have h3 : 0 ≤ δ₀ / (16 * δX * Cb) * W := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 h3]
  -- eventual estimates
  have hwb : ∀ᶠ i in (U : Filter ℕ), hhat G' (ws i) ≤ 2 * c₂ * M i := by
    filter_upwards [hht] with i hi
    have := hhat_sub_le G' (zs' i) (zs i)
    linarith [hi.1.2, hi.2.2]
  set ε : ℝ := κ * c₁ / (4 * G'.n) with hε
  have hn0 : (0 : ℝ) < G'.n := by exact_mod_cast hn1
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hrow : ∀ᶠ i in (U : Filter ℕ), ∀ l : I, rowHtInf G' (blkI l) (bI l) (ws i) ≤ ε * M i := by
    refine Filter.eventually_all.2 fun l => ?_
    have h0 := Hnorm.rowHt_tendsto_zero_of_isZero G' p w hq hG' hmax' U M hU (blkI l) (bI l) ws
      (2 * c₂) hwb (hA0 l.1)
    filter_upwards [(tendsto_order.1 h0).2 ε hε0] with i hi
    have hM := hU.2.1 i
    rw [div_lt_iff₀ hM] at hi
    exact hi.le
  set big : ℝ := G'.n * |cZ| + 2 * G'.n * Cψ + κ * W * |CG| with hbig
  obtain ⟨i, hiZ, hih, hir, hiw, hiM⟩ := ((hgenZ Z hZ hXZ).and (hht.and (hrow.and
    (hwb.and (hMU.eventually_gt_atTop big))))).exists
  set y := pairSeq zs zs' i with hy
  have hyX : y ∈ X := by
    refine ⟨?_, ?_⟩
    · have : (fun k => y (Fin.castAdd G'.n k)) = zs i := funext fun k => Fin.append_left _ _ k
      rw [this]; exact hz i
    · have : (fun k => y (Fin.natAdd G'.n k)) = zs' i := funext fun k => Fin.append_right _ _ k
      rw [this]; exact hz' i
  have hineq := hcZ y ⟨hyX, hiZ⟩
  -- upper bound for each term
  have hMi := hU.2.1 i
  have hterm : ∀ j, ZilberPink.Infra.FFHeight.stdHeight Fq Kb (eval y (F j)) ≤
      W * (ε * M i) + R0 * (2 * c₂ * M i) + Cψ := by
    intro j
    have he : eval y (F j) = rowEvalB G' G'.cd.cls (fun k => (m Nn (e2 j) k : Kb)) (ws i) := by
      rw [hF]
      simp only []
      rw [WeakZilberPink.eval_aeval_polyMap, hμP]
      rfl
    rw [he]
    have h1 := canHeight_approx_le G' hG' hmax' (bI (e2 j)) (m Nn (e2 j)) (hmint Nn (e2 j)) Nn L
      (hL _) ρ0 hρ0.le (hmb Nn (e2 j)) (ws i)
    have h2 := abs_le.1 (hCl (blkI (e2 j)) (rowEvalB G' G'.cd.cls (fun k => (m Nn (e2 j) k : Kb))
      (ws i)))
    have h3 := hCψl (blkI (e2 j))
    have h4 : W * rowHtInf G' (blkI (e2 j)) (bI (e2 j)) (ws i) ≤ W * (ε * M i) :=
      mul_le_mul_of_nonneg_left (hir (e2 j)) (by positivity)
    have hh0 : 0 ≤ hhat G' (ws i) := ZilberPink.Infra.FFHeight.canHeightProd_nonneg _ _
    have h5 : ρ0 ^ (G'.cd.ψ (blkI (e2 j))).r * hhat G' (ws i) ≤ R0 * (2 * c₂ * M i) :=
      mul_le_mul (hR0l _) hiw hh0 hR00
    linarith
  have hsum : ∑ j, ZilberPink.Infra.FFHeight.stdHeight Fq Kb (eval y (F j)) ≤
      2 * (W * (ε * M i) + R0 * (2 * c₂ * M i) + Cψ) := by
    refine (Finset.sum_le_sum fun j _ => hterm j).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hXv, nsmul_eq_mul]
    push_cast; ring
  -- lower bound for the projective height
  have hproj := sum_stdHeight_le_projHeight (Fq := Fq) y
  rw [Fin.sum_univ_add] at hproj
  have hl : ∀ k, y (Fin.castAdd G'.n k) = zs i k := fun k => Fin.append_left _ _ k
  have hr : ∀ k, y (Fin.natAdd G'.n k) = zs' i k := fun k => Fin.append_right _ _ k
  simp only [hl, hr] at hproj
  have e1 := abs_le.1 (hCG (zs i))
  have e2' := abs_le.1 (hCG (zs' i))
  have hh : hhat G' (zs i) = ZilberPink.Infra.FFHeight.canHeightProd G'.φ (zs i) := rfl
  have hh' : hhat G' (zs' i) = ZilberPink.Infra.FFHeight.canHeightProd G'.φ (zs' i) := rfl
  have hA : 2 * (c₁ * M i) - 2 * CG ≤ ((G'.n + G'.n : ℕ) : ℝ) * projHeight Fq y := by
    have := hih.1.1; have := hih.2.1
    rw [hh] at *; rw [hh'] at *
    linarith
  push_cast at hA
  have hA0 : 0 ≤ projHeight Fq y := by
    have := Sec5BHPos.stdHeight_le_projHeight (Fq := Fq) y (Fin.castAdd G'.n ⟨0, hn1⟩)
    exact (ZilberPink.Infra.FFHeight.stdHeight_nonneg _).trans this
  -- combine
  have hb : κ * W * projHeight Fq y ≤ coef * projHeight Fq y :=
    mul_le_mul_of_nonneg_right hcoefκ hA0
  have hnε : (G'.n : ℝ) * (2 * (W * (ε * M i))) = κ * W * c₁ * M i / 2 := by
    rw [hε]; field_simp; ring
  have hNW' : (1 + 4 * R0 * c₂) * (2 * G'.n) ≤ W * (κ * c₁) := by
    have := hNW
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hn1' : (1 : ℝ) ≤ G'.n := by exact_mod_cast hn1
  exact surface_final_arith hn1' (by positivity) hMi hineq hsum hb hA hnε hNW' hiM

/-- **Case `B` a curve on which `μ` is nonconstant** (manuscript l. 414). If the pairs
`(z_i, z'_i)` are `𝒰`-generic in a curve `B ⊆ C' × C'` and `w_i = z'_i - z_i` is not
`𝒰`-eventually constant, there is a contradiction.
Route: `Γ = genCl U w` (= closure `μ(B)`) is an irreducible curve (image of the curve `B`, not a
point); `h(w_i)/M_i` is bounded above and below (height comparison of the proof of
`lem:curveheight` on `B` for the nonconstant `μ` and `pr_1`); `J_Γ ≠ 0` is special with
`E`-rational `Lie`, so by `hker` some row `b` of `A'` is not in `N_Γ ⊗ E_{λ,∞}`; `CurveheightStmt`
on `Γ` gives `𝔥(b[w]) > 0`, against `hA0` (through eq:hnorm, `rowHt_eq_frakH`, D-LIMIT). -/
theorem curve_case (hch : CurveheightStmt Fq Kb)
    {Ki : Type z} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
    [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]
    (p : ℕ) [Fact p.Prime] [CharP Kb p] [PerfectRing Kb p] (w : ℕ)
    (hq : Fintype.card Fq = p ^ w) (U : Ultrafilter ℕ) (M : ℕ → ℝ)
    (hU : UltraSetting U M)
    (G' : ProdModule Fq Kb) (hG' : IsNormalized G') (hmax' : HasMaxOrders G')
    (C' : Set (Fin G'.n → Kb)) (hC' : IsIrred C') (hd : varDim C' = 1)
    {ι : Type} [Fintype ι]
    (blk' : ι → Fin G'.cd.ℓ) (A' : ∀ l, G'.Idx (blk' l) → Einf G' (blk' l))
    (hker : ∀ R : G'.RelSys,
      (∀ v ∈ R.lieSet (C := Ki), ∀ l, ∑ j, iotaRow G' Ki (A' l) j * v j = 0) → R.dim = 0)
    (zs zs' : ℕ → Fin G'.n → Kb) (hz : ∀ i, zs i ∈ C') (hz' : ∀ i, zs' i ∈ C')
    (hht : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ i in (U : Filter ℕ),
      (c₁ * M i ≤ hhat G' (zs i) ∧ hhat G' (zs i) ≤ c₂ * M i) ∧
      (c₁ * M i ≤ hhat G' (zs' i) ∧ hhat G' (zs' i) ≤ c₂ * M i))
    (hA0 : ∀ l, IsZeroInCompl (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U
      (rowLL p w U G' (A' l)) (uPt U G' (fun i => zs' i - zs i)))
    (hB1 : varDim (genCl U (fun i => Sum.elim (zs i) (zs' i))) = 1)
    (hnc : ∀ c : Fin G'.n → Kb, ¬ ∀ᶠ i in (U : Filter ℕ), zs' i - zs i = c)
    (hzfin : ∀ b, {i | zs i = b}.Finite) :
    False := by
  classical
  obtain ⟨c₁, c₂, hc₁, hc₂, hht⟩ := hht
  have hMU : Tendsto M (U : Filter ℕ) atTop :=
    hU.2.2.mono_left (hU.1.trans Nat.cofinite_eq_atTop.le)
  set ws : ℕ → Fin G'.n → Kb := fun i => zs' i - zs i with hws
  let e : Fin G'.n ⊕ Fin G'.n ≃ Fin (G'.n + G'.n) := finSumFinEquiv
  let ρ : Fin (G'.n + G'.n) → MvPolynomial (Fin G'.n ⊕ Fin G'.n) Kb := fun k => X (e.symm k)
  set P' : ℕ → Fin (G'.n + G'.n) → Kb :=
    fun i => WeakZilberPink.polyMap ρ (Sum.elim (zs i) (zs' i)) with hP'
  have hPl : ∀ i k, P' i (e (Sum.inl k)) = zs i k := fun i k => by
    simp [hP', ρ, WeakZilberPink.polyMap]
  have hPr : ∀ i k, P' i (e (Sum.inr k)) = zs' i k := fun i k => by
    simp [hP', ρ, WeakZilberPink.polyMap]
  have hznc : ∀ b, ¬ ∀ᶠ i in (U : Filter ℕ), zs i = b := fun b h =>
    not_mem_of_finite hU.1 (hzfin b) h
  have hB'1 : varDim (genCl U P') = 1 := by
    refine varDim_genCl_eq_one U P' ((varDim_genCl_image_le U _ ρ).trans hB1.le) ?_
    intro b h
    refine hznc (fun k => b (e (Sum.inl k))) ?_
    filter_upwards [h] with i hi
    funext k
    rw [← hPl, hi]
  have hB'irr := isIrred_genCl U P'
  let μ : Fin G'.n → MvPolynomial (Fin (G'.n + G'.n)) Kb :=
    fun k => X (e (Sum.inr k)) - X (e (Sum.inl k))
  have hμ : ∀ i k, eval (P' i) (μ k) = ws i k := fun i k => by
    simp [μ, hPl, hPr, hws]
  have hμ' : (fun i => WeakZilberPink.polyMap μ (P' i)) = ws := by
    funext i k
    exact hμ i k
  have hΓirr := isIrred_genCl U ws
  have hΓ1 : varDim (genCl U ws) = 1 := by
    refine varDim_genCl_eq_one U ws ?_ hnc
    have := varDim_genCl_image_le U P' μ
    rw [hμ'] at this
    exact this.trans hB'1.le
  have hevB := eventually_mem_genCl U P'
  obtain ⟨k₁, hk₁⟩ : ∃ k, 0 < genDeg (genCl U P')
      (fun _ : Unit => (X (e (Sum.inl k)) : MvPolynomial (Fin (G'.n + G'.n)) Kb)) := by
    by_contra hcon
    push Not at hcon
    have hc : ∀ k, ∃ c : Kb, ∀ y ∈ genCl U P', eval y (X (e (Sum.inl k))) = c := fun k =>
      (CurveHeight.genDeg_eq_zero_iff _ hB'irr hB'1 _).1 (Nat.le_zero.1 (hcon k))
    choose c hc using hc
    refine hznc c ?_
    filter_upwards [hevB] with i hi
    funext k
    have := hc k (P' i) hi
    rwa [eval_X, hPl] at this
  obtain ⟨k₀, hk₀⟩ : ∃ k, 0 < genDeg (genCl U P') (fun _ : Unit => μ k) := by
    by_contra hcon
    push Not at hcon
    have hc : ∀ k, ∃ c : Kb, ∀ y ∈ genCl U P', eval y (μ k) = c := fun k =>
      (CurveHeight.genDeg_eq_zero_iff _ hB'irr hB'1 _).1 (Nat.le_zero.1 (hcon k))
    choose c hc using hc
    refine hnc c ?_
    filter_upwards [hevB] with i hi
    funext k
    have := hc k (P' i) hi
    rwa [hμ] at this
  obtain ⟨A₃, B₃, hA₃, h₃⟩ := RigidHeights.curve_le_sum (Fq := Fq) _ hB'irr hB'1
    (e (Sum.inl k₁)) hk₁ μ k₀ hk₀
  obtain ⟨A₁, B₁, hA₁, h₁⟩ := RigidHeights.curve_sum_le (Fq := Fq) _ hB'irr hB'1
    (e (Sum.inl k₁)) hk₁ (fun k => (X (e (Sum.inl k)) : MvPolynomial (Fin (G'.n + G'.n)) Kb))
  obtain ⟨CG, hCG⟩ := ZilberPink.Infra.FFHeight.exists_abs_canHeightProd_sub_le G'.φ
  have hneg : ∀ y, hhat G' (-y) = hhat G' y := fun y => by
    show ZilberPink.Infra.FFHeight.canHeightProd G'.φ (-y) =
      ZilberPink.Infra.FFHeight.canHeightProd G'.φ y
    unfold ZilberPink.Infra.FFHeight.canHeightProd
    simp [ZilberPink.Infra.FFHeight.canHeight_neg]
  have hwup : ∀ i, hhat G' (ws i) ≤ hhat G' (zs' i) + hhat G' (zs i) := fun i => by
    have h1 := ZilberPink.Infra.FFHeight.canHeightProd_add_le G'.φ (zs' i) (-(zs i))
    rw [← sub_eq_add_neg] at h1
    have h2 := hneg (zs i)
    change hhat G' (zs' i - zs i) ≤ _
    change hhat G' (zs' i - zs i) ≤ hhat G' (zs' i) + hhat G' (-(zs i)) at h1
    rw [h2] at h1
    exact h1
  obtain ⟨d₁, d₂, hd₁, hd₂, hwb⟩ := RigidHeights.cmp_eventually hMU (A := 2 * c₂) (B := 0)
    (A' := A₁ * A₃ / c₁) (B' := (A₁ * (A₃ * CG + B₃) + B₁ + CG) / c₁) (by positivity)
    (by positivity)
    (by
      filter_upwards [hht] with i hi
      have := hwup i
      linarith [hi.1.2, hi.2.2])
    (by
      filter_upwards [hht, hevB] with i hi hiB
      have s1 := h₁ (P' i) hiB
      simp only [eval_X, hPl] at s1
      have s3 := h₃ (P' i) hiB
      simp only [hμ, hPl] at s3
      have e1 := abs_le.1 (hCG (zs i))
      have e2 := abs_le.1 (hCG (ws i))
      have hh : hhat G' (zs i) = ZilberPink.Infra.FFHeight.canHeightProd G'.φ (zs i) := rfl
      have hh' : hhat G' (ws i) = ZilberPink.Infra.FFHeight.canHeightProd G'.φ (ws i) := rfl
      have t1 : hS (zs i k₁) ≤ A₃ * (hhat G' (ws i) + CG) + B₃ := by
        have h4 : ∑ k, hS (ws i k) ≤ hhat G' (ws i) + CG := by rw [hh']; linarith
        have := mul_le_mul_of_nonneg_left h4 hA₃.le
        linarith
      have t2 : ∑ k, hS (zs i k) ≤ A₁ * (A₃ * (hhat G' (ws i) + CG) + B₃) + B₁ := by
        have := mul_le_mul_of_nonneg_left t1 hA₁.le
        linarith
      have t3 : c₁ * M i ≤ A₁ * (A₃ * (hhat G' (ws i) + CG) + B₃) + B₁ + CG := by
        have := hi.1.1
        rw [hh] at this
        linarith
      rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ hc₁]
      nlinarith)
  obtain ⟨w', M', hU', hQ', heq⟩ := modify_seq hU ws
    (fun y m => y ∈ genCl U ws ∧ d₁ * m ≤ hhat G' y ∧ hhat G' y ≤ d₂ * m)
    (by filter_upwards [eventually_mem_genCl U ws, hwb] with i h1 h2; exact ⟨h1, h2⟩)
  obtain ⟨cU, hcU, hlim, c, hc, hdist⟩ := hch G' hG' hmax' (genCl U ws) hΓirr hΓ1 U M' hU' w'
    (fun i => (hQ' i).1) ⟨d₁, d₂, hd₁, hd₂, fun i => ⟨(hQ' i).2.1, (hQ' i).2.2⟩⟩
  have hdist0 : ∀ l, distInfC G' (constSubC G' (genCl U ws) (blk' l)) (A' l) = 0 := by
    intro l
    have h1 := hlim (blk' l) (A' l)
    have h1' : Tendsto (fun i => rowHtInf G' (blk' l) (A' l) (ws i) / M i) (U : Filter ℕ) _ :=
      h1.congr' (by filter_upwards [heq] with i hi; rw [hi.1, hi.2])
    have h0 := Hnorm.rowHt_tendsto_zero_of_isZero G' p w hq hG' hmax' U M hU (blk' l) (A' l) ws
      d₂ (by filter_upwards [hwb] with i hi; exact hi.2) (hA0 l)
    have huniq := tendsto_nhds_unique h1' h0
    have hle := hdist (blk' l) (A' l)
    rw [huniq] at hle
    have hnn : 0 ≤ distInfC G' (constSubC G' (genCl U ws) (blk' l)) (A' l) :=
      Real.sInf_nonneg (by
        rintro t ⟨d, -, rfl⟩
        exact Real.iSup_nonneg fun _ => norm_nonneg _)
    have hp0 := pow_nonneg hnn (G'.cd.ψ (blk' l)).r
    have hpow : distInfC G' (constSubC G' (genCl U ws) (blk' l)) (A' l) ^ (G'.cd.ψ (blk' l)).r = 0 := by
      refine le_antisymm ?_ hp0
      by_contra hpos
      push Not at hpos
      have := mul_pos hc hpos
      linarith
    exact (pow_eq_zero_iff (ne_of_gt (G'.cd.ψ (blk' l)).r_pos)).1 hpow
  have hR0 := hker (relSysConst G' hG' (genCl U ws))
    (fun v hv l => lie_killed_of_dist_zero G' hG' (genCl U ws) (A' l) (hdist0 l) v hv)
  obtain ⟨p0, hp0⟩ := WeakZilberPink.Optimal.irred_nonempty hΓirr
  have hsub := subset_transl_specialSet_const G' hG' (genCl U ws) hΓirr hp0
  have := WeakZilberPink.varDim_mono hsub
  rw [OptimalProofs.varDim_transl_specialSet G' p0, hR0, hΓ1] at this
  exact absurd this (by decide)

/-- **`prop:rigid`** from `lem:diffpos`, `lem:curveheight` and `lem:nfrel` (for `s ≥ 2`). -/
theorem rigid_pairs_of_deps (hdp : DiffposStmt.{v, w, z} Fq Kb) (hch : CurveheightStmt Fq Kb)
    (hnf : NfrelStmt.{v, w} Fq Kb) :
    RigidPairsStmt.{v, w, z} Fq Kb := by
  intro G p _ _ _ w Ki _ _ _ _ _ _ hP hT hSiu hq qQ γ Cv K U M x S hbd xs hxs G' π blk' A' hQ σ
  have hQ0 := hQ
  obtain ⟨hG', hmax', -, hπK, -, ⟨bnd, hbnd⟩, hrank, hker, hC'irr, hC'd, hJ, hD2, -, -⟩ := hQ0
  have hU := hbd.ultra
  set C' := zarCl (polyMap π Kb '' Cv) with hC'def
  set zs : ℕ → Fin G'.n → Kb := fun i => polyMap π Kb (x i) with hzs
  set zs' : ℕ → Fin G'.n → Kb := fun i => polyMap π Kb (fun j => σ i (x i j)) with hzs'
  have hxC : ∀ i, x i ∈ Cv := fun i => (hbd.opt i).2.1 rfl
  have hz : ∀ i, zs i ∈ C' := fun i =>
    zeroLocus_vanishingIdeal_le _ ⟨x i, hxC i, rfl⟩
  have hz' : ∀ i, zs' i ∈ C' := fun i =>
    zeroLocus_vanishingIdeal_le _ ⟨_, galois_mem_of_definedOver K hbd.defC (σ i) (hxC i), rfl⟩
  have hfin : ∀ b, {i | zs i = b}.Finite := by
    intro b
    have h1 : (Cv ∩ polyMap π Kb ⁻¹' {b}).Finite := (hbnd b).1
    refine (h1.preimage (hbd.inj.injOn)).subset ?_
    intro i hi
    exact ⟨hxC i, hi⟩
  by_cases hconst : ∃ c : Fin G'.n → Kb, ∀ᶠ i in (U : Filter ℕ), zs' i - zs i = c
  · -- remaining case
    obtain ⟨c, hc⟩ := hconst
    refine ⟨c, mem_stabSet_of_eventually hU.1 hC'irr hC'd hz hfin c ?_, hc⟩
    filter_upwards [hc] with i hi
    rw [← hi, add_sub_cancel]
    exact hz' i
  · exfalso
    have hnc : ∀ c : Fin G'.n → Kb, ¬ ∀ᶠ i in (U : Filter ℕ), zs' i - zs i = c :=
      fun c h => hconst ⟨c, h⟩
    have hBsub : genCl U (fun i => Sum.elim (zs i) (zs' i)) ⊆
        WeakZilberPink.DimCoset.prodPts C' C' :=
      genCl_subset (WeakZilberPink.DimCoset.isZarClosed_prodPts hC'irr.1 hC'irr.1)
        (Eventually.of_forall fun i => WeakZilberPink.DimCoset.elim_mem_prodPts (hz i) (hz' i))
    have hpt : ∀ b, genCl U (fun i => Sum.elim (zs i) (zs' i)) ≠ {b} := by
      intro b hb
      have hev := eventually_eq_of_genCl_eq_singleton hb
      have h1 : {i | zs i = b ∘ Sum.inl} ∈ (U : Filter ℕ) := by
        filter_upwards [hev] with i hi
        rw [← hi]
        rfl
      exact not_mem_of_finite hU.1 (hfin _) h1
    have hht := hhat_bounds G p w qQ γ Cv K U M x S hbd xs G' π blk' A' hQ σ
    have hA0 := fun l => rowEq_diff G p w qQ Cv K U M hU.2.1 x S xs G' π blk' A' hQ σ l
    rcases prod_trichotomy hC'irr hC'd (isIrred_genCl U _) hBsub hpt with hB | hB
    · exact surface_case hdp hP hT hSiu p w hq U M hU G' hG' hmax' C' hC'irr hC'd hJ hD2
        (card_rows_ge_two hnf G hP hT qQ γ Cv K U M x S hbd) blk' A' hrank hker zs zs' hz hz'
        hht hA0 hB
    · exact curve_case hch p w hq U M hU G' hG' hmax' C' hC'irr hC'd blk' A' hker zs zs' hz hz'
        hht hA0 hB hnc hfin

end Main

end

end ZilberPinkCurves.Rigid
