module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkCurves.Infra.Stmts
public import DrinfeldZilberPinkLowDim.Proofs.Admissible
public import DrinfeldZilberPinkLowDim.Proofs.ZL3
public import DrinfeldZilberPinkLowDim.Proofs.ZL2Final
public import DrinfeldZilberPinkLowDim.Proofs.ParamConstruction
public import DrinfeldZilberPinkCurves.Proofs.NormalSplit
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.SpecialClosure

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# `lem:normal`: curves in normal form (Lemma 3.3 of the paper)

Leaf S3-NORMAL of `goals/zp-curves`. Proves `normal_form_exists_proof : NormalFormExistsStmt Fq Kb`.

## Route (differs from the paper, see `goals/zp-curves/MANUSCRIPT_ISSUES.md`)

The paper builds `G'' = G_J × G_Q` from two maps `g_J`, `g_Q` of [LD, Lemma 3.8] and needs a
product of `ProdModule`s with merged class data. Here `G'' = G` itself: with `T` the free
coordinates of a relation system `R` (the pivot construction of `ParamConstr`), the map
`g(w) = g_J(w|_T) + w|_{Tᶜ}` is an admissible endomorphism of `G`, equal to the identity on the
coordinates off `T` and mapping the coordinates supported on `T` onto `H_R`. Then `qQ` marks the
coordinates off `T`, and `G''.cd.ℓ ≤ G.cd.ℓ` is trivial.

## Structure

* `coord_special` (L1): coordinate subgroups of a normalized product are special.
* `pivot_split` (L2): the map `g` above (a copy of `ParamConstr.param_construction_proof` with
  the extra coordinates).
* `fibre_component` (L3a), `special_eq_univ` (L3c), `closure_coordJ` (L3d), `gamma_closure`
  (L3e): the component argument of the paper.
* `normal_form_exists_proof`: assembly.
-/

universe u v w

namespace ZilberPinkCurves.Normal

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkCurves

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb)

/-- The coordinate subspace `{x | x_i = 0 for i ∈ S}`. -/
def zeroOn (S : Set (Fin G.n)) : Set (Fin G.n → Kb) := {x | ∀ i ∈ S, x i = 0}

/-- Coordinate-fixing sets are Zariski closed. -/
theorem isZarClosed_fixed {n : ℕ} (I : Set (Fin n)) (c : Fin n → Kb) :
    IsZarClosed {w : Fin n → Kb | ∀ i ∈ I, w i = c i} := by
  refine ⟨Ideal.span ((fun i : Fin n => (MvPolynomial.X i - MvPolynomial.C (c i) :
    MvPolynomial (Fin n) Kb)) '' I), ?_⟩
  ext w
  rw [MvPolynomial.zeroLocus_span]
  simp [sub_eq_zero]

/-- The vanishing ideal of a coordinate subspace is prime. -/
theorem isPrime_vanishing_zeroOn (S : Set (Fin G.n)) :
    (MvPolynomial.vanishingIdeal Kb (zeroOn G S)).IsPrime := by
  classical
  let ψ : MvPolynomial (Fin G.n) Kb →ₐ[Kb] MvPolynomial (Fin G.n) Kb :=
    MvPolynomial.aeval (fun i => if i ∈ S then 0 else MvPolynomial.X i)
  have key : ∀ (y : Fin G.n → Kb) (f : MvPolynomial (Fin G.n) Kb),
      MvPolynomial.aeval y (ψ f) = MvPolynomial.aeval (fun i => if i ∈ S then 0 else y i) f := by
    intro y f
    have := congrArg (fun F : MvPolynomial (Fin G.n) Kb →ₐ[Kb] Kb => F f)
      (MvPolynomial.comp_aeval (R := Kb) (f := fun i => if i ∈ S then
        (0 : MvPolynomial (Fin G.n) Kb) else MvPolynomial.X i) (MvPolynomial.aeval y))
    simp only [AlgHom.comp_apply] at this
    simp only [ψ]
    rw [this]
    refine congrArg (fun g => MvPolynomial.aeval g f) ?_
    funext i
    by_cases hi : i ∈ S <;> simp [hi]
  have hmask : ∀ y : Fin G.n → Kb, (fun i => if i ∈ S then (0 : Kb) else y i) ∈ zeroOn G S := by
    intro y i hi; simp [hi]
  have : MvPolynomial.vanishingIdeal Kb (zeroOn G S) = RingHom.ker ψ := by
    ext f
    rw [MvPolynomial.mem_vanishingIdeal_iff, RingHom.mem_ker]
    constructor
    · intro h
      apply MvPolynomial.funext
      intro y
      have h1 := h _ (hmask y)
      rw [← key] at h1
      simpa using h1
    · intro h x hx
      have h1 := key x f
      rw [h, map_zero] at h1
      have hx' : (fun i => if i ∈ S then (0 : Kb) else x i) = x := by
        funext i; by_cases hi : i ∈ S
        · simp [hi, hx i hi]
        · simp [hi]
      rw [hx'] at h1
      exact h1.symm
  rw [this]
  exact RingHom.ker_isPrime _

/-- **L1.** Coordinate subgroups of a normalized product are special subgroups. -/
theorem coord_special (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hG : IsNormalized G)
    (S : Set (Fin G.n)) : ∃ R : G.RelSys, R.specialSet Kb = zeroOn G S := by
  classical
  let F : Finset (Fin G.n) := Finset.univ.filter fun i => i ∈ S
  let e : Fin F.card → Fin G.n := fun k => F.orderEmbOfFin rfl k
  have he : Function.Injective e := (F.orderEmbOfFin rfl).injective
  have heS : ∀ k, e k ∈ S := fun k => by
    exact (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem F rfl k)).2
  have heS' : ∀ i ∈ S, ∃ k, e k = i := fun i hi => by
    have : i ∈ Set.range (F.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; simpa [F] using hi
    exact this
  let G₂ := ParamConstr.subProd G e
  let P : Fin G₂.n → MvPolynomial (Fin G.n) Kb := fun k => MvPolynomial.X (e k)
  have hP' : ∀ x : Fin G.n → Kb, ZilberPinkLowDim.polyMap P Kb x = fun k => x (e k) := by
    intro x; funext k; simp [ZilberPinkLowDim.polyMap, P]
  have hlin : IsALinear G G₂ Kb P := by
    refine ⟨fun x y => ?_, fun a x => ?_⟩
    · rw [hP', hP', hP']; rfl
    · rw [hP', hP']; rfl
  have hsurj : Function.Surjective (ZilberPinkLowDim.polyMap P Kb) := by
    intro y
    refine ⟨fun j => if h : ∃ k, e k = j then y h.choose else 0, ?_⟩
    rw [hP']; funext k
    have h : ∃ k', e k' = e k := ⟨k, rfl⟩
    simp only [h, dif_pos]
    rw [he h.choose_spec]
  have hmap := ZilberPinkLowDim.normalized_map_proof hP hT G G₂ hG
    (ParamConstr.subProd_isNormalized G e hG) P hlin hsurj
  have hZ0 : IsSpecialVar G₂ Kb ({0} : Set (Fin G₂.n → Kb)) := by
    refine ⟨0, G₂.topRel, Infra.isTorsion_zero, ?_⟩
    rw [G₂.topRel_specialSet Kb (fun i => G₂.β_ne_zero i)]
    ext x; simp [transl]
  have hpre : ZilberPinkLowDim.polyMap P Kb ⁻¹' {0} = zeroOn G S := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hP', zeroOn, Set.mem_setOf_eq]
    constructor
    · intro h i hi
      obtain ⟨k, rfl⟩ := heS' i hi
      exact congrFun h k
    · intro h; funext k; exact h _ (heS k)
  have hirr : IsIrred (zeroOn G S) := by
    refine ⟨?_, ?_⟩
    · have := isZarClosed_fixed (Kb := Kb) S (0 : Fin G.n → Kb)
      simpa [zeroOn] using this
    · exact isPrime_vanishing_zeroOn G S
  have hcomp : IsComponentOf (zeroOn G S) (ZilberPinkLowDim.polyMap P Kb ⁻¹' {0}) := by
    rw [hpre]
    exact ⟨hirr, subset_rfl, fun X' _ h1 h2 => Set.Subset.antisymm h2 h1⟩
  obtain ⟨t, R, -, hR⟩ := hmap.2 {0} (zeroOn G S) hZ0 hcomp
  have h0 : (0 : Fin G.n → Kb) ∈ transl t (R.specialSet Kb) := by
    rw [← hR]; intro i _; rfl
  exact ⟨R, by
    have := AdmissibleProof.transl_eq_of_zero_mem R t h0
    rw [← this, ← hR]⟩

/-- **L2.** The split endomorphism. For a relation system `R` there are a set `T` of coordinates
(the free coordinates of `R`) and an admissible `A`-linear endomorphism `g` of `G` which is the
identity on the vectors vanishing on `T` and maps the vectors supported on `T` onto `H_R`.
Route: copy of `ZilberPinkLowDim.ParamConstr.param_construction_proof`, [LD, Lemma 3.8]. -/
theorem pivot_split (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (R : G.RelSys) :
    ∃ (T : Finset (Fin G.n)) (g : Fin G.n → MvPolynomial (Fin G.n) Kb),
      IsALinear G G Kb g ∧ IsAdmissible G G Kb g ∧
        polyMap g Kb '' zeroOn G (↑T)ᶜ = R.specialSet Kb ∧
        ∀ w ∈ zeroOn G (↑T : Set (Fin G.n)), polyMap g Kb w = w :=
  NormalSplit.pivot_split_aux hP hT G hG hmax R

/-- **L3a.** A component of `g⁻¹(Cv)` mapping onto `Cv` lies in one fibre `{w_Q = γ_Q}`. -/
theorem fibre_component (T : Finset (Fin G.n)) (g : Fin G.n → MvPolynomial (Fin G.n) Kb)
    (hadm : IsAdmissible G G Kb g) (R : G.RelSys)
    (hJ : polyMap g Kb '' zeroOn G (↑T)ᶜ = R.specialSet Kb)
    (hQ : ∀ w ∈ zeroOn G (↑T : Set (Fin G.n)), polyMap g Kb w = w)
    (Cv : Set (Fin G.n → Kb)) (hC : IsIrred Cv) (hR : R.IsClosureOf Kb Cv) :
    ∃ (Z : Set (Fin G.n → Kb)) (γ : Fin G.n → Kb), IsComponentOf Z (polyMap g Kb ⁻¹' Cv) ∧
      polyMap g Kb '' Z = Cv ∧ γ ∈ zeroOn G (↑T : Set (Fin G.n)) ∧
      ∀ z ∈ Z, ∀ i, i ∉ T → z i = γ i := by
  classical
  obtain ⟨⟨x₀, hx₀, hCx₀⟩, -⟩ := hR
  obtain ⟨a₀, ha₀⟩ := hadm.surj x₀
  set K := hadm.finite_ker.toFinset
  -- the fibres
  let F : (Fin G.n → Kb) → Set (Fin G.n → Kb) := fun k =>
    {w | ∀ i ∈ (↑T : Set (Fin G.n))ᶜ, w i = (a₀ + k) i}
  have hcov : polyMap g Kb ⁻¹' Cv ⊆ ⋃ k ∈ K, F k := by
    intro w hw
    have h1 : polyMap g Kb w ∈ transl x₀ (R.specialSet Kb) := hCx₀ hw
    rw [ALProof.mem_transl_iff, ← hJ] at h1
    obtain ⟨u, hu, hgu⟩ := h1
    refine Set.mem_iUnion₂.2 ⟨w - a₀ - u, ?_, fun i hi => ?_⟩
    · rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, AdmissibleProof.map_sub hadm,
        AdmissibleProof.map_sub hadm, hgu, ha₀]
      abel
    · simp [hu i hi]
  -- a component mapping onto `Cv`
  have hY : IsZarClosed (polyMap g Kb ⁻¹' Cv) := AdmissibleProof.isZarClosed_preimage hC.1
  have hfin : {Z | IsComponentOf Z (polyMap g Kb ⁻¹' Cv)}.Finite :=
    Infra.setOf_isComponentOf_finite hY
  have hcov' : Cv ⊆ ⋃ Z ∈ hfin.toFinset, polyMap g Kb '' Z := by
    intro z' hz'
    obtain ⟨y, rfl⟩ := hadm.surj z'
    obtain ⟨Z, hZ, hyZ⟩ := Optimal.exists_component_superset hY
      (Anomalous.isIrred_singleton y) (Set.singleton_subset_iff.2 hz')
    exact Set.mem_iUnion₂.2 ⟨Z, hfin.mem_toFinset.2 hZ, y, hyZ rfl, rfl⟩
  obtain ⟨Z₀, hZ₀mem, hCZ₀⟩ := AdmissibleProof.irred_subset_biUnion hC _ _
    (fun Z hZ => AdmissibleProof.isZarClosed_image hadm (hfin.mem_toFinset.1 hZ).1.1) hcov'
  have hZ₀ := hfin.mem_toFinset.1 hZ₀mem
  have himg : polyMap g Kb '' Z₀ = Cv :=
    le_antisymm (Set.image_subset_iff.2 hZ₀.2.1) hCZ₀
  obtain ⟨k, -, hk⟩ := AdmissibleProof.irred_subset_biUnion hZ₀.1 K F
    (fun k _ => by
      have := isZarClosed_fixed (Kb := Kb) ((↑T : Set (Fin G.n))ᶜ) (a₀ + k)
      exact this) (hZ₀.2.1.trans hcov)
  refine ⟨Z₀, fun i => if i ∈ T then 0 else (a₀ + k) i, hZ₀, himg, ?_, ?_⟩
  · intro i hi
    exact if_pos (Finset.mem_coe.1 hi)
  · intro z hz i hi
    show z i = if i ∈ T then 0 else (a₀ + k) i
    rw [if_neg hi]
    exact hk hz i hi

/-- **L3c.** The only special variety containing a lift `Z` of a curve with `⟨Cv⟩ = G` is `G`. -/
theorem special_eq_univ (g : Fin G.n → MvPolynomial (Fin G.n) Kb) (hadm : IsAdmissible G G Kb g)
    (Z : Set (Fin G.n → Kb)) (hZ : IsIrred Z)
    (huniv : IsSpecialClosure G Kb Set.univ (polyMap g Kb '' Z))
    (S : Set (Fin G.n → Kb)) (hS : IsSpecialVar G Kb S) (hZS : Z ⊆ S) : S = Set.univ := by
  have himg := hadm.image_special S hS
  have hsub : polyMap g Kb '' S = Set.univ :=
    Set.eq_univ_of_univ_subset (huniv.2.2 _ himg (Set.image_mono hZS))
  obtain ⟨t, R, -, rfl⟩ := hS
  have hirr : IsIrred (transl t (R.specialSet Kb)) :=
    ALProof.isIrred_transl t (ZilberPinkLowDim.ParamProof.isIrred_specialSet' R)
  refine Periodic.eq_of_subset_of_varDim_le hirr
    (ZilberPinkLowDim.ParamProof.isIrred_univ' G) (Set.subset_univ _) ?_
  have h := AdmissibleProof.varDim_image hadm (transl t (R.specialSet Kb))
  rw [hsub] at h
  exact h.le

/-- **L3d.** `J_Z = G_J × {0}`. -/
theorem closure_coordJ (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hG : IsNormalized G)
    (T : Finset (Fin G.n)) (g : Fin G.n → MvPolynomial (Fin G.n) Kb)
    (hadm : IsAdmissible G G Kb g) (R : G.RelSys)
    (hJ : polyMap g Kb '' zeroOn G (↑T)ᶜ = R.specialSet Kb)
    (Cv Z : Set (Fin G.n → Kb)) (hR : R.IsClosureOf Kb Cv) (hZ : IsIrred Z)
    (hZC : polyMap g Kb '' Z = Cv) (γ : Fin G.n → Kb)
    (hZγ : ∀ z ∈ Z, ∀ i, i ∉ T → z i = γ i) (R'' : G.RelSys) (hR'' : R''.IsClosureOf Kb Z) :
    R''.specialSet Kb = zeroOn G (↑T)ᶜ := by
  obtain ⟨RJ, hRJ⟩ := coord_special G hP hT hG (↑T : Set (Fin G.n))ᶜ
  obtain ⟨⟨x₀, hx₀, hZx₀⟩, hmin⟩ := hR''
  obtain ⟨R₁, hR₁, himg⟩ := AdmissibleProof.invariants_J hadm Z hZ R'' ⟨⟨x₀, hx₀, hZx₀⟩, hmin⟩
  rw [hZC] at hR₁
  have hHR : R₁.specialSet Kb = R.specialSet Kb :=
    Set.Subset.antisymm (hR₁.2 R hR.1) (hR.2 R₁ hR₁.1)
  have hsub : R''.specialSet Kb ⊆ zeroOn G (↑T)ᶜ := by
    rw [← hRJ]
    refine hmin RJ ⟨x₀, hx₀, fun z hz => ?_⟩
    rw [ALProof.mem_transl_iff, hRJ]
    intro i hi
    have hi' : i ∉ T := hi
    show (z - x₀) i = 0
    simp [hZγ z hz i hi', hZγ x₀ hx₀ i hi']
  have hirr1 : IsIrred (R''.specialSet Kb) := ZilberPinkLowDim.ParamProof.isIrred_specialSet' R''
  have hirr2 : IsIrred (zeroOn G (↑T)ᶜ) := hRJ ▸ ZilberPinkLowDim.ParamProof.isIrred_specialSet' RJ
  refine Periodic.eq_of_subset_of_varDim_le hirr1 hirr2 hsub ?_
  have h1 := AdmissibleProof.varDim_image hadm (R''.specialSet Kb)
  have h2 := AdmissibleProof.varDim_image hadm (zeroOn G (↑T)ᶜ)
  rw [himg, hHR, ← hJ] at h1
  rw [← h1, ← h2]

/-- **L3e.** `⟨γ⟩ = {0} × G_Q`. -/
theorem gamma_closure (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hG : IsNormalized G)
    (T : Finset (Fin G.n)) (Z : Set (Fin G.n → Kb)) (γ : Fin G.n → Kb)
    (hγ : γ ∈ zeroOn G (↑T : Set (Fin G.n))) (hZγ : ∀ z ∈ Z, ∀ i, i ∉ T → z i = γ i)
    (hZuniv : ∀ S, IsSpecialVar G Kb S → Z ⊆ S → S = Set.univ) :
    IsSpecialClosure G Kb (zeroOn G (↑T : Set (Fin G.n))) {γ} := by
  classical
  obtain ⟨RJ, hRJ⟩ := coord_special G hP hT hG (↑T : Set (Fin G.n))ᶜ
  obtain ⟨RQ, hRQ⟩ := coord_special G hP hT hG (↑T : Set (Fin G.n))
  have hQspec : IsSpecialVar G Kb (zeroOn G (↑T : Set (Fin G.n))) :=
    ⟨0, RQ, Infra.isTorsion_zero, by rw [hRQ]; ext x; simp [transl]⟩
  refine ⟨hQspec, Set.singleton_subset_iff.2 hγ, fun S' hS' hγS' => ?_⟩
  have hγS : γ ∈ S' := hγS' rfl
  -- the component of `S' ∩ zeroOn T` through `γ`
  have hcl : IsZarClosed (S' ∩ zeroOn G (↑T : Set (Fin G.n))) :=
    Infra.isZarClosed_inter (AdmissibleProof.isZarClosed_specialVar hS')
      (by rw [← hRQ]; exact SpecialGeneric.specialSet_isZarClosed Kb RQ)
  obtain ⟨S2, hS2, hγS2⟩ := Optimal.exists_component_superset hcl
    (Anomalous.isIrred_singleton γ) (Set.singleton_subset_iff.2 ⟨hγS, hγ⟩)
  have hS2spec : IsSpecialVar G Kb S2 := by
    let F : Bool → Set (Fin G.n → Kb) := fun b => if b then S' else zeroOn G (↑T : Set (Fin G.n))
    have hF : (⋂ b, F b) = S' ∩ zeroOn G (↑T : Set (Fin G.n)) := by
      ext x; simp [F, Bool.forall_bool, and_comm]
    refine normalized_inter_proof G hP hT hG F (fun b => ?_) S2 (hF ▸ hS2)
    cases b
    · exact hQspec
    · exact hS'
  obtain ⟨t2, R2, ht2, hS2eq⟩ := hS2spec
  have hS2sub : S2 ⊆ zeroOn G (↑T : Set (Fin G.n)) := hS2.2.1.trans Set.inter_subset_right
  have hSig : IsSpecialVar G Kb (transl t2 ((R2.sumL RJ).specialSet Kb)) := ⟨t2, R2.sumL RJ, ht2, rfl⟩
  have hsum : (R2.sumL RJ).specialSet Kb =
      Set.image2 (· + ·) (R2.specialSet Kb) (RJ.specialSet Kb) :=
    (specialSet_inter_add_proof G R2 RJ).2
  have hZSig : Z ⊆ transl t2 ((R2.sumL RJ).specialSet Kb) := by
    intro z hz
    have hγ2 : γ ∈ transl t2 (R2.specialSet Kb) := hS2eq ▸ hγS2 rfl
    rw [ALProof.mem_transl_iff] at hγ2
    rw [ALProof.mem_transl_iff, hsum]
    refine ⟨γ - t2, hγ2, z - γ, ?_, by abel⟩
    rw [hRJ]
    intro i hi
    show (z - γ) i = 0
    simp [hZγ z hz i (show i ∉ T from hi)]
  have huniv := hZuniv _ hSig hZSig
  intro x hx
  have hxSig : x ∈ transl t2 ((R2.sumL RJ).specialSet Kb) := huniv ▸ Set.mem_univ x
  rw [ALProof.mem_transl_iff, hsum] at hxSig
  obtain ⟨h, hh, j, hj, hhj⟩ := hxSig
  rw [hRJ] at hj
  have hs : t2 + h ∈ S2 := by
    rw [hS2eq]; rw [ALProof.mem_transl_iff]; simpa using hh
  have hs' := hS2sub hs
  have hhj' : h + j = x - t2 := hhj
  have hj0 : j = 0 := by
    funext i
    by_cases hi : i ∈ T
    · have h1 : x i = 0 := hx i hi
      have h2 : (t2 + h) i = 0 := hs' i hi
      have h3 := congrFun hhj' i
      simp only [Pi.add_apply, Pi.sub_apply] at h3 h2
      simp only [Pi.zero_apply]
      linear_combination h3 - h2 + h1
    · exact hj i hi
  have hxe : x = t2 + h := by
    rw [hj0, add_zero] at hhj'
    rw [hhj']; abel
  rw [hxe]
  exact (hS2.2.1 hs).1

/-- **`lem:normal`** (Lemma 3.3). -/
theorem normal_form_exists_proof : NormalFormExistsStmt Fq Kb := by
  intro G hP hT hG hmax Cv hC hd huniv
  obtain ⟨R, hR, -⟩ := special_closure_proof G Cv hC
  obtain ⟨T, g, hlin, hadm, hJ, hQ⟩ := pivot_split G hP hT hG hmax R
  obtain ⟨Z, γ, hZ, hZC, hγ, hZγ⟩ := fibre_component G T g hadm R hJ hQ Cv hC hR
  have hdim : varDim Z = 1 := by
    rw [← hd, ← hZC]
    exact (AdmissibleProof.varDim_image hadm Z).symm
  have hZuniv : ∀ S, IsSpecialVar G Kb S → Z ⊆ S → S = Set.univ := fun S hS hZS =>
    special_eq_univ G g hadm Z hZ.1 (hZC ▸ huniv) S hS hZS
  refine ⟨G, g, fun i => decide (i ∉ T), γ, Z, ⟨hG, hmax, hZ.1, hdim, ?_, ?_, ?_, ?_⟩, hlin, hadm,
    hZ, hZC, le_rfl⟩
  · intro i hi
    have : i ∈ T := by simpa using hi
    exact hγ i this
  · intro x hx i hi
    have : i ∉ T := by simpa using hi
    exact hZγ x hx i this
  · intro R'' hR''
    have := closure_coordJ G hP hT hG T g hadm R hJ Cv Z hR hZ.1 hZC γ hZγ R'' hR''
    rw [this]
    ext x
    simp [coordJ, zeroOn]
  · have := gamma_closure G hP hT hG T Z γ hγ hZγ hZuniv
    convert this using 2
    ext x
    simp [coordQ, zeroOn]


end

end ZilberPinkCurves.Normal
