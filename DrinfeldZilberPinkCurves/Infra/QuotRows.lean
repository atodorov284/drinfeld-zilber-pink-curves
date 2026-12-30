module

public import DrinfeldZilberPinkLowDim.Infra.QuotientMap

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# The quotient map `f_N` with its pivot rows exposed (leaf D-QUOT)

Adapted from `ZilberPinkLowDim.Infra.QuotientMap.normalized_quotient_map_max`
(`Infra/QuotientMap.lean`, frozen LD, not edited; also copied in `Infra/BdFinQuot.lean`): the same
construction `G' = quotModule G s`, `f = (rowPoly N_q)_q`, returning the pivot package
(`QuotientProof.exists_pivot_package`) together with `A`-linearity, surjectivity and the kernel.
-/

universe v w

namespace ZilberPinkCurves.QuotRows

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink MvPolynomial
  ZilberPinkLowDim ZilberPinkLowDim.Infra.QuotientMap

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

variable (G : ProdModule Fq Kb)

/-- **The quotient map with exposed pivot rows**, adapted from
`ZilberPinkLowDim.Infra.QuotientMap.normalized_quotient_map_max`. -/
theorem quot_rows (hG : IsNormalized G) (R : G.RelSys) :
    ∃ (s : Fin G.cd.ℓ → ℕ) (N : ∀ lam, Fin (s lam) → G.Idx lam → ℕ → Kb)
      (pc : (Σ lam, Fin (s lam)) → Fin G.n) (hpc : ∀ q, G.cd.cls (pc q) = q.1),
      (∀ lam i, IsRow G lam (N lam i)) ∧
      (∀ lam k, ∃ c ∈ R.R lam, ∀ j, N lam k j 0 = (c j : Kb) * G.β j.1) ∧
      Function.Injective pc ∧ (∀ q, N q.1 q.2 ⟨pc q, hpc q⟩ 0 ≠ 0) ∧
      (∀ q q', q ≠ q' → ∀ h : G.cd.cls (pc q') = q.1, N q.1 q.2 ⟨pc q', h⟩ = 0) ∧
      (∀ lam, s lam = Module.finrank (G.E lam) (R.R lam)) ∧
      IsALinear G (quotModule G s) Kb
        (fun i => rowPoly G (N (quotEquiv G s i).1 (quotEquiv G s i).2)) ∧
      Function.Surjective (ZilberPinkLowDim.polyMap
        (fun i => rowPoly G (N (quotEquiv G s i).1 (quotEquiv G s i).2)) Kb) ∧
      (∃ T : Set (Fin G.n → Kb), T.Finite ∧
        {x | ZilberPinkLowDim.polyMap
          (fun i => rowPoly G (N (quotEquiv G s i).1 (quotEquiv G s i).2)) Kb x = 0} =
          ⋃ t ∈ T, transl t (R.specialSet Kb)) := by
  classical
  obtain ⟨s, N, pc, hpc, hrow, hc, hinj, hdiag, hoff, hJ, heval, -⟩ :=
    QuotientProof.exists_pivot_package G (C := Kb) hG R
  let e : Fin (quotModule G s).n ≃ (Σ lam, Fin (s lam)) := quotEquiv G s
  let f : Fin (quotModule G s).n → MvPolynomial (Fin G.n) Kb :=
    fun i => rowPoly G (N (e i).1 (e i).2)
  have hfe : ∀ y i, ZilberPinkLowDim.polyMap f Kb y i = rowMap G (N (e i).1 (e i).2) y :=
    fun y i => QuotientProof.aeval_rowPoly G (hrow _ _) y
  have hfe' : ∀ y (q : Σ lam, Fin (s lam)),
      ZilberPinkLowDim.polyMap f Kb y (e.symm q) = rowMap G (N q.1 q.2) y := by
    intro y q
    rw [hfe, e.apply_symm_apply]
  have hHker : ∀ y ∈ R.specialSet Kb, ∀ q : Σ lam, Fin (s lam), rowMap G (N q.1 q.2) y = 0 :=
    fun y hy q => QuotientProof.rowMap_eq_zero_of_mem G hG R (hrow q.1 q.2) (hc q.1 q.2) hy
  have hHgrp := (WeakZilberPink.special_isConnAlgSubgroup_proof G (C := Kb) R).1.1
  have hJ' : ∀ j ∈ SpecialGeneric.Jset R, ¬ ∃ q, pc q = j := fun j hj ⟨q, hq⟩ => (hJ j).1 hj q hq
  -- `A`-linearity
  have hlin : IsALinear G (quotModule G s) Kb f := by
    refine ⟨fun x y => funext fun i => ?_, fun a y => funext fun i => ?_⟩
    · rw [Pi.add_apply, hfe, hfe, hfe, QuotientProof.rowMap_add G (hrow _ _)]
    · rw [hfe, rowMap_Phi G hG (hrow _ _)]
      show _ = evalAdd (Fintype.card Fq) (phiAG ((quotModule G s).φ i) a) _
      rw [quotModule_φ, hfe]
      rfl
  -- surjectivity
  have hroot : ∀ q : Σ lam, Fin (s lam), ∀ z : Kb, ∃ r : Kb,
      evalAdd (Fintype.card Fq) (N q.1 q.2 ⟨pc q, hpc q⟩) r = z := by
    intro q z
    obtain ⟨B, hB⟩ := (hrow q.1 q.2 ⟨pc q, hpc q⟩).2.2.1
    exact QuotientProof.evalAdd_surjective hB (hdiag q) z
  have hsurj : Function.Surjective (ZilberPinkLowDim.polyMap f Kb) := by
    intro z
    choose r hr using fun q => hroot q (z (e.symm q))
    let y : Fin G.n → Kb := fun j => if h : ∃ q, pc q = j then r h.choose else 0
    have hyJ : ∀ j ∈ SpecialGeneric.Jset R, y j = 0 := fun j hj => by
      simp only [y, dif_neg (hJ' j hj)]
    have hypc : ∀ q, y (pc q) = r q := by
      intro q
      have h : ∃ q', pc q' = pc q := ⟨q, rfl⟩
      simp only [y, dif_pos h]
      rw [hinj h.choose_spec]
    refine ⟨y, funext fun i => ?_⟩
    obtain ⟨q, rfl⟩ := e.symm.surjective i
    rw [hfe', heval y hyJ q, hypc, hr]
  -- the kernel
  have hkerT : ∃ T : Set (Fin G.n → Kb), T.Finite ∧
      {x | ZilberPinkLowDim.polyMap f Kb x = 0} = ⋃ t ∈ T, transl t (R.specialSet Kb) := by
    let T : Set (Fin G.n → Kb) :=
      {t | (∀ q : Σ lam, Fin (s lam), rowMap G (N q.1 q.2) t = 0) ∧
        ∀ j ∈ SpecialGeneric.Jset R, t j = 0}
    have hfker : ∀ x, ZilberPinkLowDim.polyMap f Kb x = 0 ↔
        ∀ q : Σ lam, Fin (s lam), rowMap G (N q.1 q.2) x = 0 := by
      intro x
      constructor
      · intro h q
        rw [← hfe', h, Pi.zero_apply]
      · intro h
        funext i
        obtain ⟨q, rfl⟩ := e.symm.surjective i
        rw [hfe', h q, Pi.zero_apply]
    have hTfin : T.Finite := by
      have hfin : (Set.pi Set.univ fun q : Σ lam, Fin (s lam) =>
          {x : Kb | evalAdd (Fintype.card Fq) (N q.1 q.2 ⟨pc q, hpc q⟩) x = 0}).Finite := by
        refine Set.Finite.pi fun q => ?_
        obtain ⟨B, hB⟩ := (hrow q.1 q.2 ⟨pc q, hpc q⟩).2.2.1
        exact QuotientProof.finite_evalAdd_eq_zero hB (hdiag q)
      refine Set.Finite.of_finite_image (f := fun t q => t (pc q)) (hfin.subset ?_) ?_
      · rintro _ ⟨t, ⟨htk, htJ⟩, rfl⟩ q _
        simp only [Set.mem_setOf_eq]
        rw [← heval t htJ q]
        exact htk q
      · rintro t ⟨-, htJ⟩ t' ⟨-, htJ'⟩ h
        funext j
        by_cases hj : j ∈ SpecialGeneric.Jset R
        · rw [htJ j hj, htJ' j hj]
        · have : ∃ q, pc q = j := by
            by_contra hq
            push Not at hq
            exact hj ((hJ j).2 hq)
          obtain ⟨q, rfl⟩ := this
          exact congrFun h q
    refine ⟨T, hTfin, ?_⟩
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
    rw [hfker]
    constructor
    · intro hy
      obtain ⟨h, hh, hhy⟩ := QuotientProof.exists_specialSet_free G R y
      refine ⟨y - h, ⟨fun q => ?_, fun j hj => by rw [Pi.sub_apply, hhy j hj, sub_self]⟩,
        h, hh, by simp⟩
      rw [sub_eq_add_neg, QuotientProof.rowMap_add G (hrow _ _),
        QuotientProof.rowMap_neg G (hrow _ _), hy q, hHker h hh q, neg_zero, add_zero]
    · rintro ⟨t, ⟨htk, -⟩, h, hh, rfl⟩ q
      rw [QuotientProof.rowMap_add G (hrow _ _), htk q, hHker h hh q, add_zero]
  refine ⟨s, N, pc, hpc, hrow, hc, hinj, hdiag, hoff, fun lam => ?_, hlin, hsurj, hkerT⟩
  rw [← SpecialGeneric.card_piv R lam, ← Fintype.card_fin (s lam), ← Fintype.card_coe]
  have hmem : ∀ k : Fin (s lam), (⟨pc ⟨lam, k⟩, hpc ⟨lam, k⟩⟩ : G.Idx lam) ∈ SpecialGeneric.piv R lam := by
    intro k
    have h1 : pc ⟨lam, k⟩ ∉ SpecialGeneric.Jset R := fun h => (hJ _).1 h ⟨lam, k⟩ rfl
    simp only [SpecialGeneric.Jset, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h1
    have key : ∀ (i : Fin G.n) (h : G.cd.cls i = lam),
        (⟨i, rfl⟩ : G.Idx (G.cd.cls i)) ∈ SpecialGeneric.piv R (G.cd.cls i) →
        (⟨i, h⟩ : G.Idx lam) ∈ SpecialGeneric.piv R lam := by
      intro i h hm; subst h; exact hm
    exact key _ _ h1
  refine Fintype.card_congr (Equiv.ofBijective (fun k => ⟨_, hmem k⟩) ⟨fun k k' h => ?_, ?_⟩)
  · have := hinj (congrArg (fun x : SpecialGeneric.piv R lam => (x.1 : G.Idx lam).1) h)
    simpa using this
  · rintro ⟨⟨i, hi⟩, hip⟩
    have h1 : i ∉ SpecialGeneric.Jset R := by
      simp only [SpecialGeneric.Jset, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
      subst hi; exact hip
    have : ∃ q, pc q = i := by
      by_contra hq; push Not at hq; exact h1 ((hJ i).2 hq)
    obtain ⟨⟨l, k⟩, hq⟩ := this
    have hl : l = lam := by
      have := hpc ⟨l, k⟩
      simp only at this
      rw [hq] at this
      exact this.symm.trans hi
    subst hl
    exact ⟨k, Subtype.ext (Subtype.ext hq)⟩

end

end ZilberPinkCurves.QuotRows
