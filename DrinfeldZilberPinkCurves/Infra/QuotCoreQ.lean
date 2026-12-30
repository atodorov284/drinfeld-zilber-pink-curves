module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkCurves.Infra.QuotRows
public import DrinfeldZilberPinkLowDim.Proofs.ZL3
public import DrinfeldZilberPinkLowDim.Proofs.ZL2
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.ALAux
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.Optimal
public import DrinfeldZilberPinkLowDim.Proofs.ZL6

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
# The quotient map attached to row spaces (leaf D-QUOT, `core_quotient`)

Manuscript l. 381-383. For `J`-supported row spaces `D_λ`, the relation system `RL_λ = β⁻¹ D_λ`
gives (`QuotRows.quot_rows`) the quotient `G' = quotModule G s` and `π = f_N`; this file checks the
properties used by `lem:quotient`.
-/

universe v w

namespace ZilberPinkCurves.QuotCoreQ

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5 ZilberPinkLowDim.Infra.QuotientMap

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

variable (G : ProdModule Fq Kb)

/-- The `J`-supported rows of block `λ` over `E_λ`. -/
def JSupp (qQ : Fin G.n → Bool) (lam : Fin G.cd.ℓ) (D : Submodule (G.E lam) (G.Idx lam → G.E lam)) :
    Prop :=
  ∀ c ∈ D, ∀ j : G.Idx lam, qQ j.1 = true → c j = 0

theorem core_quotient_proof (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hG : IsNormalized G) (hmax : HasMaxOrders G) (qQ : Fin G.n → Bool)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (D : ∀ lam, Submodule (G.E lam) (G.Idx lam → G.E lam)) (hDJ : ∀ lam, JSupp G qQ lam (D lam))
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
        (∀ j : G.Idx lam, ∑ k, (a k : Kb) * Nk k j.1 0 = 0) → a = 0) := by
  classical
  -- `β_j ∈ E_λ`, `β_j ≠ 0`
  have hβE : ∀ lam (j : G.Idx lam), G.β j.1 ∈ G.E lam := fun lam j => by
    have h := QuotientProof.beta_mem_endDiffs G hG j.1
    rw [j.2] at h
    exact IntermediateField.subset_adjoin _ _ h
  have hβ0 : ∀ i, G.β i ≠ 0 := ZL6.beta_ne_zero G
  let bE : ∀ lam, G.Idx lam → G.E lam := fun lam j => ⟨G.β j.1, hβE lam j⟩
  have hbE0 : ∀ lam j, bE lam j ≠ 0 := fun lam j h => hβ0 j.1 (congrArg Subtype.val h)
  let φe : ∀ lam, (G.Idx lam → G.E lam) ≃ₗ[G.E lam] (G.Idx lam → G.E lam) := fun lam =>
    { toFun := fun c j => c j * bE lam j
      invFun := fun c j => c j * (bE lam j)⁻¹
      map_add' := fun c d => by funext j; simp [add_mul]
      map_smul' := fun r c => by funext j; simp [mul_assoc]
      left_inv := fun c => by funext j; simp [mul_assoc, mul_inv_cancel₀ (hbE0 lam j)]
      right_inv := fun c => by funext j; simp [mul_assoc, inv_mul_cancel₀ (hbE0 lam j)] }
  let RL : G.RelSys := ⟨fun lam => (D lam).comap (φe lam).toLinearMap⟩
  obtain ⟨s, N, pc, hpc, hrow, hc, hinj, hdiag, hoff, hsr, hlin, hsurj, T, hTf, hker⟩ :=
    QuotRows.quot_rows G hG RL
  set e : Fin (quotModule G s).n ≃ (Σ lam, Fin (s lam)) := quotEquiv G s with he
  set π : Fin (quotModule G s).n → MvPolynomial (Fin G.n) Kb :=
    fun i => rowPoly G (N (e i).1 (e i).2) with hπdef
  let lamOf : Fin (quotModule G s).n → Fin G.cd.ℓ := fun k => (e k).1
  let Nk : Fin (quotModule G s).n → Fin G.n → ℕ → Kb := fun k j =>
    if h : G.cd.cls j = (e k).1 then N (e k).1 (e k).2 ⟨j, h⟩ else 0
  have hNk : ∀ k (j : G.Idx (lamOf k)), Nk k j.1 = N (e k).1 (e k).2 j := fun k j => by
    show (if h : G.cd.cls j.1 = (e k).1 then N (e k).1 (e k).2 ⟨j.1, h⟩ else 0) = _
    rw [dif_pos j.2]
  have hNk0 : ∀ k j, G.cd.cls j ≠ lamOf k → Nk k j = 0 := fun k j h => by
    show (if h : G.cd.cls j = (e k).1 then N (e k).1 (e k).2 ⟨j, h⟩ else 0) = _
    rw [dif_neg h]
  have hcD : ∀ lam (k : Fin (s lam)), ∃ c ∈ D lam, ∀ j, N lam k j 0 = (c j : Kb) := by
    intro lam k
    obtain ⟨c, hcR, hcj⟩ := hc lam k
    exact ⟨φe lam c, hcR, fun j => by rw [hcj j]; rfl⟩
  have hNQ : ∀ lam (k : Fin (s lam)) (j : G.Idx lam), qQ j.1 = true → N lam k j = 0 := by
    intro lam k j hj
    by_contra hne
    obtain ⟨c, hcD', hcj⟩ := hcD lam k
    exact (hrow lam k j).coeff_zero_ne_zero hne (by rw [hcj j, hDJ lam c hcD' j hj]; rfl)
  have hevz : ∀ (x : Kb), evalAdd (Fintype.card Fq) (0 : ℕ → Kb) x = 0 := fun x => by
    simp [evalAdd]
  have hπN : ∀ y k, polyMap π Kb y k = ∑ j, evalAdd (Fintype.card Fq) (Nk k j) (y j) := by
    intro y k
    show MvPolynomial.aeval y (rowPoly G (N (e k).1 (e k).2)) = _
    rw [QuotientProof.aeval_rowPoly G (hrow _ _) y]
    unfold rowMap
    rw [← Fintype.sum_subtype_add_sum_subtype (fun j => G.cd.cls j = lamOf k)]
    rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun j : {j // ¬ G.cd.cls j = lamOf k} =>
      evalAdd (Fintype.card Fq) (Nk k j.1) (y j.1)) (fun j _ => by rw [hNk0 k j.1 j.2, hevz]),
      add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hNk k j]
  -- `Nk` at a pivot index
  have hNq : ∀ (q : Σ lam, Fin (s lam)) (j : Fin G.n) (hj : G.cd.cls j = q.1),
      Nk (e.symm q) j = N q.1 q.2 ⟨j, hj⟩ := by
    intro q j hj
    obtain ⟨k, rfl⟩ : ∃ k, q = e k := ⟨e.symm q, (e.apply_symm_apply q).symm⟩
    rw [Equiv.symm_apply_apply]
    show (if h : G.cd.cls j = (e k).1 then N (e k).1 (e k).2 ⟨j, h⟩ else 0) = _
    rw [dif_pos hj]
  -- bound on the degrees
  have hBd : ∀ k j, ∃ B : ℕ, ∀ i, B < i → Nk k j i = 0 := by
    intro k j
    by_cases h : G.cd.cls j = (e k).1
    · obtain ⟨B, hB⟩ := (hrow (e k).1 (e k).2 ⟨j, h⟩).2.2.1
      refine ⟨B, fun i hi => ?_⟩
      show (if h : G.cd.cls j = (e k).1 then N (e k).1 (e k).2 ⟨j, h⟩ else 0) i = 0
      rw [dif_pos h]; exact hB i hi
    · exact ⟨0, fun i _ => by rw [hNk0 k j h]; rfl⟩
  choose Bf hBf using hBd
  set Dd : ℕ := Finset.univ.sup (fun p : Fin (quotModule G s).n × Fin G.n => Bf p.1 p.2) with hDd
  have hDd' : ∀ k j e', Dd < e' → Nk k j e' = 0 := fun k j e' he' =>
    hBf k j e' (lt_of_le_of_lt (Finset.le_sup (f := fun p : Fin (quotModule G s).n × Fin G.n => Bf p.1 p.2)
      (Finset.mem_univ (k, j))) he')
  -- the row spaces have dimension `s λ`
  have hsD : ∀ lam, s lam = Module.finrank (G.E lam) (D lam) := by
    intro lam
    rw [hsr lam]
    show Module.finrank (G.E lam) ((D lam).comap (φe lam).toLinearMap) = _
    rw [Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]
  -- the pivot vectors of block `λ`
  have hmemE : ∀ lam (kk : Fin (s lam)) (j : G.Idx lam), N lam kk j 0 ∈ G.E lam := fun lam kk j =>
    IntermediateField.subset_adjoin _ _ ⟨_, hrow lam kk j, rfl⟩
  let v : ∀ lam, Fin (s lam) → (G.Idx lam → G.E lam) := fun lam kk j => ⟨N lam kk j 0, hmemE lam kk j⟩
  have hvD : ∀ lam kk, v lam kk ∈ D lam := by
    intro lam kk
    obtain ⟨c, hcD', hcj⟩ := hcD lam kk
    have : v lam kk = c := funext fun j => Subtype.ext (hcj j)
    rw [this]; exact hcD'
  have hvind : ∀ lam (g : Fin (s lam) → G.E lam), (∀ j : G.Idx lam, ∑ kk, (g kk : Kb) * N lam kk j 0 = 0) →
      g = 0 := by
    intro lam g hg
    funext kk
    have h := hg ⟨pc ⟨lam, kk⟩, hpc ⟨lam, kk⟩⟩
    rw [Finset.sum_eq_single kk] at h
    · have hd := hdiag ⟨lam, kk⟩
      exact Subtype.ext ((mul_eq_zero.1 h).resolve_right hd)
    · intro kk' _ hne
      have := hoff ⟨lam, kk'⟩ ⟨lam, kk⟩ (fun h' => hne (by cases h'; rfl)) (hpc ⟨lam, kk⟩)
      simp only at this
      rw [this]; simp
    · intro h'; exact absurd (Finset.mem_univ kk) h'
  have hvspan : ∀ lam, ∀ c ∈ D lam, ∃ g : Fin (s lam) → G.E lam, ∀ j : G.Idx lam,
      (c j : Kb) = ∑ kk, (g kk : Kb) * N lam kk j 0 := by
    intro lam c hc'
    let vD : Fin (s lam) → D lam := fun kk => ⟨v lam kk, hvD lam kk⟩
    have hli : LinearIndependent (G.E lam) vD := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      refine congrFun (hvind lam g fun j => ?_)
      have := congrArg (fun x : D lam => ((x : G.Idx lam → G.E lam) j : Kb)) hg
      simpa [vD, v, Finset.sum_apply] using this
    have htop := hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hsD lam])
    have hmem : (⟨c, hc'⟩ : D lam) ∈ Submodule.span (G.E lam) (Set.range vD) := by
      rw [htop]; trivial
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun (G.E lam)).1 hmem
    refine ⟨g, fun j => ?_⟩
    have := congrArg (fun x : D lam => ((x : G.Idx lam → G.E lam) j : Kb)) hg
    simp [vD, v, Finset.sum_apply] at this
    rw [← this]
  -- classes of `G'`
  obtain ⟨lam0, hlam0⟩ := hD0
  have hspos : ∀ lam, D lam ≠ ⊥ → 0 < s lam := fun lam h => by
    rw [hsD lam]; exact Nat.pos_of_ne_zero (fun h' => h (Submodule.finrank_eq_zero.1 h'))
  set k0 : Fin (quotModule G s).n := e.symm ⟨lam0, ⟨0, hspos lam0 hlam0⟩⟩ with hk0
  let clsOf : Fin G.cd.ℓ → Fin (quotModule G s).cd.ℓ := fun lam =>
    if h : 0 < s lam then (clsEquiv G s).symm ⟨lam, h⟩ else (quotModule G s).cd.cls k0
  have hcls : ∀ k, (quotModule G s).cd.cls k = clsOf (lamOf k) := by
    intro k
    have hp : 0 < s (lamOf k) := lt_of_le_of_lt (Nat.zero_le _) (e k).2.isLt
    exact (dif_pos (t := fun h => (clsEquiv G s).symm ⟨lamOf k, h⟩)
      (e := fun _ => (quotModule G s).cd.cls k0) hp).symm
  have hψ : ∀ k, (quotModule G s).cd.ψ ((quotModule G s).cd.cls k) = G.cd.ψ (lamOf k) := fun k => by
    exact congrArg G.cd.ψ (clsEquiv_quotCls G s k)
  have hlamq : ∀ q, lamOf (e.symm q) = q.1 := fun q => by
    show (e (e.symm q)).1 = q.1
    rw [Equiv.apply_symm_apply]
  have hex : ∀ lam, D lam ≠ ⊥ → ∃ k, lamOf k = lam := fun lam h =>
    ⟨e.symm ⟨lam, ⟨0, hspos lam h⟩⟩, hlamq _⟩
  have hclsOf : ∀ lam (h : 0 < s lam), clsOf lam = (clsEquiv G s).symm ⟨lam, h⟩ := fun lam h =>
    dif_pos (t := fun h => (clsEquiv G s).symm ⟨lam, h⟩)
      (e := fun _ => (quotModule G s).cd.cls k0) h
  have hclsinj : ∀ k lam, D lam ≠ ⊥ → (quotModule G s).cd.cls k = clsOf lam → lamOf k = lam := by
    intro k lam hD h
    have hp : 0 < s (lamOf k) := lt_of_le_of_lt (Nat.zero_le _) (e k).2.isLt
    rw [hcls k, hclsOf _ hp, hclsOf _ (hspos lam hD)] at h
    exact congrArg Subtype.val ((clsEquiv G s).symm.injective h)
  have he1 : ∀ k, ∃ c ∈ D (lamOf k), ∀ j : G.Idx (lamOf k), Nk k j.1 0 = (c j : Kb) := by
    intro k
    obtain ⟨c, hc', hcj⟩ := hcD (e k).1 (e k).2
    exact ⟨c, hc', fun j => by rw [hNk k j]; exact hcj j⟩
  -- reindexing sums over the coordinates of `G'`
  have hreind : ∀ (F : Fin (quotModule G s).n → Kb), ∑ k, F k = ∑ l, ∑ kk : Fin (s l), F (e.symm ⟨l, kk⟩) := by
    intro F
    rw [← Equiv.sum_comp e.symm F, Fintype.sum_sigma]
  have he2 : ∀ lam, ∀ c ∈ D lam, ∃ a : Fin (quotModule G s).n → G.E lam, (∀ k, lamOf k ≠ lam → a k = 0) ∧
      ∀ j : G.Idx lam, (c j : Kb) = ∑ k, (a k : Kb) * Nk k j.1 0 := by
    intro lam c hc'
    obtain ⟨g, hg⟩ := hvspan lam c hc'
    refine ⟨fun k => ∑ kk, if e k = ⟨lam, kk⟩ then g kk else 0, fun k hk => ?_, fun j => ?_⟩
    · refine Finset.sum_eq_zero fun kk _ => if_neg fun h => hk ?_
      show (e k).1 = lam
      rw [h]
    · rw [hg j, hreind]
      rw [Finset.sum_eq_single lam]
      · refine Finset.sum_congr rfl fun kk _ => ?_
        rw [hNq ⟨lam, kk⟩ j.1 j.2]
        congr 1
        rw [IntermediateField.coe_sum, Finset.sum_eq_single kk]
        · rw [Equiv.apply_symm_apply, if_pos rfl]
        · intro kk' _ hne
          rw [Equiv.apply_symm_apply, if_neg (fun h => hne (by cases h; rfl))]; rfl
        · intro h; exact absurd (Finset.mem_univ kk) h
      · intro l _ hl
        refine Finset.sum_eq_zero fun kk _ => ?_
        rw [IntermediateField.coe_sum, Finset.sum_eq_zero, zero_mul]
        intro kk' _
        rw [Equiv.apply_symm_apply, if_neg (fun h => hl (congrArg Sigma.fst h))]; rfl
      · intro h; exact absurd (Finset.mem_univ lam) h
  have he3 : ∀ lam (a : Fin (quotModule G s).n → G.E lam), (∀ k, lamOf k ≠ lam → a k = 0) →
      (∀ j : G.Idx lam, ∑ k, (a k : Kb) * Nk k j.1 0 = 0) → a = 0 := by
    intro lam a ha hsum
    have hg := hvind lam (fun kk => a (e.symm ⟨lam, kk⟩)) fun j => by
      have h := hsum j
      rw [hreind, Finset.sum_eq_single lam] at h
      · rw [← h]
        refine Finset.sum_congr rfl fun kk _ => ?_
        rw [hNq ⟨lam, kk⟩ j.1 j.2]
      · intro l _ hl
        exact Finset.sum_eq_zero fun kk _ => by
          rw [ha _ (by rw [hlamq]; exact hl)]; simp
      · intro h'; exact absurd (Finset.mem_univ lam) h'
    funext k
    by_cases hk : lamOf k = lam
    · obtain ⟨kk, hkk⟩ : ∃ kk, e k = ⟨lam, kk⟩ := by
        rcases hq : e k with ⟨l, kk⟩
        have : l = lam := by
          have := hk; simp only [lamOf, hq] at this; exact this
        subst this; exact ⟨kk, rfl⟩
      have hk' : k = e.symm ⟨lam, kk⟩ := by rw [← hkk]; exact (e.symm_apply_apply k).symm
      rw [hk']
      exact congrFun hg kk
    · exact ha k hk
  -- coefficients in `K`
  have hcoeff : ∀ k m, (π k).coeff m ∈ K := by
    intro k m
    let Sk : AddSubmonoid (MvPolynomial (Fin G.n) Kb) :=
      { carrier := {P | ∀ m, P.coeff m ∈ K}
        add_mem' := fun ha hb m => by rw [MvPolynomial.coeff_add]; exact add_mem (ha m) (hb m)
        zero_mem' := fun m => by rw [MvPolynomial.coeff_zero]; exact zero_mem _ }
    have hmono : ∀ (a : Kb), a ∈ K → ∀ (j : Fin G.n) (d : ℕ),
        MvPolynomial.C a * MvPolynomial.X j ^ d ∈ Sk := by
      intro a ha j d m'
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
        MvPolynomial.coeff_monomial]
      split_ifs
      · exact ha
      · exact zero_mem _
    have hmem : π k ∈ Sk := by
      show rowPoly G (N (e k).1 (e k).2) ∈ Sk
      unfold rowPoly
      refine AddSubmonoid.sum_mem _ fun j _ => ?_
      by_cases hfin : (Function.support fun d : ℕ => MvPolynomial.C (N (e k).1 (e k).2 j d) *
          MvPolynomial.X j.1 ^ (Fintype.card Fq ^ d)).Finite
      · rw [finsum_eq_sum _ hfin]
        exact AddSubmonoid.sum_mem _ fun d _ =>
          hmono _ (hK.2.2 _ _ (hrow (e k).1 (e k).2 j) d) _ _
      · rw [finsum_of_infinite_support hfin]; exact zero_mem _
    exact hmem m
  -- dependence on the `G_J`-coordinates only
  have hJdep : ∀ y y' : Fin G.n → Kb, (∀ i, qQ i = false → y i = y' i) →
      polyMap π Kb y = polyMap π Kb y' := by
    intro y y' hyy
    funext k
    rw [hπN, hπN]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hq : qQ j = false
    · rw [hyy j hq]
    · have hq' : qQ j = true := by simpa using hq
      by_cases hj : G.cd.cls j = lamOf k
      · have h0 : Nk k j = 0 := by
          rw [show Nk k j = N (e k).1 (e k).2 ⟨j, hj⟩ from hNk k ⟨j, hj⟩]
          exact hNQ _ _ _ hq'
        rw [h0, hevz, hevz]
      · rw [hNk0 k j hj, hevz, hevz]
  refine ⟨quotModule G s, π, RL, T, lamOf, clsOf, Nk, Dd, quotModule_normalized G s,
    fun l => hmax _, fun k => rfl, hlin, hcoeff, hJdep, hTf, hker, ?_, ?_, hcls, hψ, hex, hclsinj, hDd',
    hπN, hNk0, fun k j => by rw [hNk k j]; exact hrow _ _ j, he1, he2, he3⟩
  · intro hsub
    haveI : Infinite Kb := IsAlgClosed.instInfinite
    set q : Σ lam, Fin (s lam) := ⟨lam0, ⟨0, hspos lam0 hlam0⟩⟩ with hq
    have hd := hdiag q
    have hi0 : qQ (pc q) = false := by
      by_contra h
      have h' : qQ (pc q) = true := by simpa using h
      exact hd (by rw [hNQ q.1 q.2 ⟨pc q, hpc q⟩ h']; rfl)
    obtain ⟨B, hB⟩ := (hrow q.1 q.2 ⟨pc q, hpc q⟩).2.2.1
    have hfin := QuotientProof.finite_evalAdd_eq_zero (Fq := Fq) (C := Kb) hB hd
    apply Set.infinite_univ (α := Kb)
    refine hfin.subset fun t _ => ?_
    have hy : (Pi.single (pc q) t : Fin G.n → Kb) ∈ RL.specialSet Kb := hsub fun i hi => by
      rw [Pi.single_apply, if_neg]
      rintro rfl; rw [hi0] at hi; exact Bool.false_ne_true hi
    have h0 := QuotientProof.rowMap_eq_zero_of_mem G hG RL (hrow q.1 q.2) (hc q.1 q.2) hy
    unfold rowMap at h0
    rw [Finset.sum_eq_single ⟨pc q, hpc q⟩] at h0
    · simpa using h0
    · intro j _ hj
      rw [Pi.single_apply, if_neg (fun h => hj (Subtype.ext h))]
      simp [evalAdd]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro R'' c B hB hBsub hne
    have hsurj' : ∀ z, ∃ y, polyMap π Kb y = z := hsurj
    obtain ⟨y0, hy0⟩ := hsurj' c
    have hadd : ∀ x y, polyMap π Kb (x + y) = polyMap π Kb x + polyMap π Kb y := hlin.1
    have hsubm : ∀ x y, polyMap π Kb (x - y) = polyMap π Kb x - polyMap π Kb y := fun x y => by
      have := hadd (x - y) y
      rw [sub_add_cancel] at this
      rw [this, add_sub_cancel_right]
    have hgrp := (special_isConnAlgSubgroup_proof (quotModule G s) (C := Kb) R'').1.1
    have hB' : IsIrred (transl (-y0) B) := ALProof.isIrred_transl (-y0) hB
    have hB'sub : transl (-y0) B ⊆ polyMap π Kb ⁻¹' R''.specialSet Kb := by
      rintro _ ⟨b, hb, rfl⟩
      obtain ⟨h, hh, hbh⟩ := hBsub hb
      simp only at hbh
      rw [Set.mem_preimage]
      show polyMap π Kb (-y0 + b) ∈ _
      rw [neg_add_eq_sub, hsubm, ← hbh, hy0, add_sub_cancel_left]
      exact hh
    have heq : polyMap π Kb = WeakZilberPink.polyMap π := polyMap_self π
    have hclosed : IsZarClosed (polyMap π Kb ⁻¹' R''.specialSet Kb) := by
      rw [heq]; exact ZL2.isZarClosed_preimage_polyMap π ⟨_, rfl⟩
    obtain ⟨Z, hZ, hB'Z⟩ := Optimal.exists_component_superset hclosed hB' hB'sub
    have hsv : IsSpecialVar (quotModule G s) Kb (R''.specialSet Kb) :=
      ⟨0, R'', ZilberPink.Infra.isTorsion_zero, by unfold transl; simp⟩
    obtain ⟨t, R', -, hZeq⟩ := (normalized_map_proof hP hT G (quotModule G s) hG
      (quotModule_normalized G s) π hlin hsurj).2 _ Z hsv hZ
    have hR'grp := (special_isConnAlgSubgroup_proof G (C := Kb) R').1.1
    refine ⟨y0 + t, R', ?_, ?_⟩
    · intro b hb
      have hmem : -y0 + b ∈ Z := hB'Z ⟨b, hb, rfl⟩
      rw [hZeq] at hmem
      obtain ⟨h, hh, hth⟩ := hmem
      simp only at hth
      refine ⟨h, hh, ?_⟩
      show y0 + t + h = b
      rw [add_assoc, hth]; abel
    · intro hJ
      apply hne
      refine Set.eq_univ_of_forall fun z => ?_
      obtain ⟨y, rfl⟩ := hsurj' z
      let yJ : Fin G.n → Kb := fun i => if qQ i = true then 0 else y i
      have hyJ : yJ ∈ coordJ G qQ := fun i hi => by simp [yJ, hi]
      have h1 : t + yJ ∈ Z := by rw [hZeq]; exact ⟨yJ, hJ hyJ, rfl⟩
      have h2 : t ∈ Z := by rw [hZeq]; exact ⟨0, hR'grp.zero_mem, add_zero t⟩
      have h1' := hZ.2.1 h1
      have h2' := hZ.2.1 h2
      have hyy : polyMap π Kb y = polyMap π Kb yJ :=
        hJdep y yJ fun i hi => by simp [yJ, hi]
      rw [hyy]
      have : polyMap π Kb yJ = polyMap π Kb (t + yJ) - polyMap π Kb t := by
        rw [hadd, add_sub_cancel_left]
      rw [this, sub_eq_add_neg]
      exact hgrp.add_mem _ h1' _ (hgrp.neg_mem _ h2')

end

end ZilberPinkCurves.QuotCoreQ
