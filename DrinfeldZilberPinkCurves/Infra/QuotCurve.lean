module

public import DrinfeldZilberPinkCurves.Infra.QuotGeom
public import DrinfeldZilberPinkLowDim.Infra.KerComponents
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.Optimal

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The quotient curve and the fibre bound (leaf D-QUOT, `quot_curve`)

For an irreducible curve `Cv` and a polynomial additive map `π` whose kernel is a finite union of
translates of a closed set `H`, with `Cv` in no translate of `H`: `closure π(Cv)` is an irreducible
curve and the fibres of `π|_{Cv}` are finite of bounded cardinality (Heintz's Bezout inequality,
`ZilberPinkLowDim.Infra.KerComponents.natCard_components_le_pow`). Proof of `thm:bd`, l. 420.
-/

universe v w

namespace ZilberPinkCurves.QuotCurve

open MvPolynomial WeakZilberPink

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- A closed set not containing an irreducible curve meets it in finitely many points. -/
theorem finite_inter {N : ℕ} {Cv H : Set (Fin N → Kb)} (hC : IsIrred Cv) (hd : varDim Cv = 1)
    (hH : IsZarClosed H) (hno : ¬ Cv ⊆ H) : (Cv ∩ H).Finite := by
  obtain ⟨I, rfl⟩ := hH
  have : ∃ f ∈ I, ¬ ∀ y ∈ Cv, eval y f = 0 := by
    by_contra hcon
    push Not at hcon
    exact hno fun y hy => mem_zeroLocus_iff.2 fun f hf => hcon f hf y hy
  obtain ⟨f, hf, hfC⟩ := this
  exact (ZilberPinkLowDim.Sec9Wiring.curve_inter_finite hC hd f hfC).subset
    fun y hy => ⟨hy.1, (mem_zeroLocus_iff.1 hy.2) f hf⟩

/-- A finite irreducible set is a point. -/
theorem eq_singleton_of_finite {N : ℕ} {W : Set (Fin N → Kb)} (hW : IsIrred W) (hfin : W.Finite)
    {z : Fin N → Kb} (hz : z ∈ W) : W = {z} := by
  classical
  have hcov : W ⊆ ⋃ w ∈ hfin.toFinset, ({w} : Set (Fin N → Kb)) := fun y hy =>
    Set.mem_iUnion₂.2 ⟨y, by simpa using hy, rfl⟩
  obtain ⟨w, -, hw⟩ := ZilberPinkLowDim.Proofs.Projection.irred_subset_of_subset_biUnion'
    hW _ _ (fun w _ => (Anomalous.isIrred_singleton w).1) hcov
  have hzw : z = w := hw hz
  subst hzw
  exact Set.Subset.antisymm hw (Set.singleton_subset_iff.2 hz)

/-- The points of a finite set `Z` are components of `Z`, so `|Z|` is at most the number of
components. -/
theorem ncard_le_components {N : ℕ} {Z : Set (Fin N → Kb)} (hZ : Z.Finite) :
    Z.ncard ≤ Nat.card {W : Set (Fin N → Kb) // IsComponentOf W Z} := by
  classical
  have hcomp : ∀ z ∈ Z, IsComponentOf ({z} : Set (Fin N → Kb)) Z := fun z hz =>
    ⟨Anomalous.isIrred_singleton z, Set.singleton_subset_iff.2 hz, fun W' hW' hzW' hW'Z =>
      eq_singleton_of_finite hW' (hZ.subset hW'Z) (hzW' rfl)⟩
  have : Finite (Set.powerset Z) := hZ.powerset.to_subtype
  have : Finite {W : Set (Fin N → Kb) // IsComponentOf W Z} :=
    Finite.of_injective (fun W => (⟨W.1, W.2.2.1⟩ : Set.powerset Z))
      (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))
  let f : Z → {W : Set (Fin N → Kb) // IsComponentOf W Z} :=
    fun z => ⟨{z.1}, hcomp z.1 z.2⟩
  have hf : Function.Injective f := by
    intro a b h
    exact Subtype.ext (Set.singleton_injective (congrArg Subtype.val h))
  have := Nat.card_le_card_of_injective f hf
  rwa [Nat.card_coe_set_eq] at this

/-- Uniformly bounded intersections of a curve with the translates of a closed set. -/
theorem bounded_inter {N : ℕ} {Cv H : Set (Fin N → Kb)} (hC : IsIrred Cv) (hd : varDim Cv = 1)
    (hH : IsZarClosed H) (hno : ∀ a, ¬ Cv ⊆ transl a H) :
    ∃ B : ℕ, ∀ a, (Cv ∩ transl a H).Finite ∧ (Cv ∩ transl a H).ncard ≤ B := by
  classical
  obtain ⟨I₁, hI₁⟩ := hC.1
  obtain ⟨I₂, hI₂⟩ := hH
  obtain ⟨S₁, hS₁⟩ := (IsNoetherian.noetherian I₁ : I₁.FG)
  obtain ⟨S₂, hS₂⟩ := (IsNoetherian.noetherian I₂ : I₂.FG)
  set D : ℕ := max 1 ((S₁ ∪ S₂).sup totalDegree)
  have hD : 1 ≤ D := le_max_left _ _
  refine ⟨D ^ N, fun a => ?_⟩
  have hHcl : IsZarClosed (transl a H) := by
    rw [hI₂]; exact ZilberPink.Infra.isZarClosed_transl a ⟨I₂, rfl⟩
  have hfin := finite_inter hC hd hHcl (hno a)
  refine ⟨hfin, (ncard_le_components hfin).trans ?_⟩
  set S : Set (MvPolynomial (Fin N) Kb) := (↑S₁ : Set (MvPolynomial (Fin N) Kb)) ∪
    (aeval fun i => (X i - C (a i) : MvPolynomial (Fin N) Kb)) ''
      (↑S₂ : Set (MvPolynomial (Fin N) Kb))
  have hZ : Cv ∩ transl a H = zeroLocus Kb (Ideal.span S) := by
    rw [hI₁, hI₂, ← hS₁, ← hS₂]
    rw [Optimal.transl_zeroLocus_span, Optimal.zeroLocus_span_inter]
  refine ZilberPinkLowDim.Infra.KerComponents.natCard_components_le_pow hD S ?_ hZ
  rintro f (hf | ⟨g, hg, rfl⟩)
  · exact (Finset.le_sup (Finset.mem_union_left _ hf)).trans (le_max_right _ _)
  · exact (Optimal.totalDegree_transl_le a g).trans
      ((Finset.le_sup (Finset.mem_union_right _ hg)).trans (le_max_right _ _))

theorem ncard_biUnion_le {N : ℕ} {ι : Type*} (s : Finset ι) (F : ι → Set (Fin N → Kb))
    (hF : ∀ i ∈ s, (F i).Finite) : (⋃ i ∈ s, F i).ncard ≤ ∑ i ∈ s, (F i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hj]
    refine (Set.ncard_union_le _ _).trans (Nat.add_le_add_left (ih fun i hi =>
      hF i (Finset.mem_insert_of_mem hi)) _)

/-- **The quotient curve and the fibre bound.** -/
theorem curve_and_fibres {N M : ℕ} {Cv : Set (Fin N → Kb)} (hC : IsIrred Cv) (hd : varDim Cv = 1)
    (π : Fin M → MvPolynomial (Fin N) Kb)
    (hadd : ∀ x y : Fin N → Kb, ZilberPinkLowDim.polyMap π Kb (x + y) =
      ZilberPinkLowDim.polyMap π Kb x + ZilberPinkLowDim.polyMap π Kb y)
    (H : Set (Fin N → Kb)) (hH : IsZarClosed H) (T : Set (Fin N → Kb)) (hT : T.Finite)
    (hker : {y | ZilberPinkLowDim.polyMap π Kb y = 0} = ⋃ t ∈ T, transl t H)
    (hno : ∀ a, ¬ Cv ⊆ transl a H) :
    IsIrred (zarCl (ZilberPinkLowDim.polyMap π Kb '' Cv)) ∧
      varDim (zarCl (ZilberPinkLowDim.polyMap π Kb '' Cv)) = 1 ∧
      ∃ b : ℕ, ∀ z, (Cv ∩ ZilberPinkLowDim.polyMap π Kb ⁻¹' {z}).Finite ∧
        (Cv ∩ ZilberPinkLowDim.polyMap π Kb ⁻¹' {z}).ncard ≤ b := by
  classical
  set f := ZilberPinkLowDim.polyMap π Kb
  have hsub : ∀ x y, f (x - y) = f x - f y := fun x y => by
    have := hadd (x - y) y
    rw [sub_add_cancel] at this
    rw [this, add_sub_cancel_right]
  -- the fibre through `y₀` lies in finitely many translates of `H`
  have hfib : ∀ y₀ ∈ Cv, Cv ∩ f ⁻¹' {f y₀} ⊆ ⋃ t ∈ hT.toFinset, (Cv ∩ transl (y₀ + t) H) := by
    intro y₀ _ y ⟨hy, hfy⟩
    have h0 : y - y₀ ∈ {y | f y = 0} := by
      show f (y - y₀) = 0
      rw [hsub, show f y = f y₀ from hfy, sub_self]
    rw [hker] at h0
    obtain ⟨t, ht, h, hh, he⟩ := Set.mem_iUnion₂.1 h0
    refine Set.mem_iUnion₂.2 ⟨t, by simpa using ht, hy, h, hh, ?_⟩
    show (fun x => y₀ + t + x) h = y
    simp only at he ⊢
    rw [add_assoc, he]; abel
  have hTcl : ∀ a, IsZarClosed (transl a H) := fun a => by
    obtain ⟨I, rfl⟩ := hH; exact ZilberPink.Infra.isZarClosed_transl a ⟨I, rfl⟩
  have hirr : IsIrred (zarCl (f '' Cv)) :=
    ZilberPinkLowDim.Proofs.Projection.isIrred_closure_image π hC
  refine ⟨hirr, ?_, ?_⟩
  · have hle : varDim (zarCl (f '' Cv)) ≤ 1 := by
      unfold zarCl
      rw [varDim_closure, ← hd]
      show varDim (ZilberPinkLowDim.polyMap π Kb '' Cv) ≤ varDim Cv
      rw [ZilberPinkLowDim.Proofs.Projection.polyMap_eq]
      exact QuotGeom.varDim_image_le π hC.2
    obtain ⟨m, hm⟩ := Optimal.varDim_irred_nat hirr
    rw [hm] at hle ⊢
    have hm1 : m ≤ 1 := by exact_mod_cast hle
    rcases Nat.lt_or_ge m 1 with h0 | h1
    · exfalso
      obtain ⟨y₀, hy₀⟩ := ZilberPinkLowDim.Sec5BH.nonempty_of_irred hC
      have hpt : ({f y₀} : Set _) = zarCl (f '' Cv) :=
        Periodic.eq_of_subset_of_varDim_le (Anomalous.isIrred_singleton _) hirr
          (Set.singleton_subset_iff.2 (zeroLocus_vanishingIdeal_le _ ⟨y₀, hy₀, rfl⟩))
          (by rw [hm, ZilberPinkLowDim.OptimalProofs.varDim_singleton]; exact_mod_cast
            (show m ≤ 0 by omega))
      have hcov : Cv ⊆ ⋃ t ∈ hT.toFinset, transl (y₀ + t) H := by
        intro y hy
        have hfy : f y ∈ ({f y₀} : Set _) := hpt ▸ zeroLocus_vanishingIdeal_le _ ⟨y, hy, rfl⟩
        have := hfib y₀ hy₀ ⟨hy, hfy⟩
        obtain ⟨t, ht, -, hyt⟩ := Set.mem_iUnion₂.1 this
        exact Set.mem_iUnion₂.2 ⟨t, ht, hyt⟩
      obtain ⟨t, -, ht⟩ := ZilberPinkLowDim.Proofs.Projection.irred_subset_of_subset_biUnion'
        hC _ _ (fun t _ => hTcl _) hcov
      exact hno _ ht
    · have : m = 1 := by omega
      rw [this]; rfl
  · obtain ⟨B, hB⟩ := bounded_inter hC hd hH hno
    refine ⟨hT.toFinset.card * B, fun z => ?_⟩
    by_cases hne : (Cv ∩ f ⁻¹' {z}).Nonempty
    · obtain ⟨y₀, hy₀, hz⟩ := hne
      have hz' : z = f y₀ := (Set.mem_singleton_iff.1 hz).symm
      subst hz'
      have hU : (⋃ t ∈ hT.toFinset, (Cv ∩ transl (y₀ + t) H)).Finite :=
        Set.Finite.biUnion hT.toFinset.finite_toSet fun t _ => (hB _).1
      refine ⟨hU.subset (hfib y₀ hy₀), (Set.ncard_le_ncard (hfib y₀ hy₀) hU).trans
        ((ncard_biUnion_le _ _ fun t _ => (hB _).1).trans ?_)⟩
      calc ∑ t ∈ hT.toFinset, (Cv ∩ transl (y₀ + t) H).ncard
          ≤ ∑ _t ∈ hT.toFinset, B := Finset.sum_le_sum fun t _ => (hB _).2
        _ = hT.toFinset.card * B := by rw [Finset.sum_const, smul_eq_mul]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne]
      simp

end

end ZilberPinkCurves.QuotCurve
