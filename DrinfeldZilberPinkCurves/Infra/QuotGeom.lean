module

public import DrinfeldZilberPinkLowDim.WeakZilberPink.Infra.VarDim
public import TauCeti.RingTheory.KrullDimension.FiniteType
public import DrinfeldZilberPinkLowDim.Proofs.Sec9Wiring
public import DrinfeldZilberPinkLowDim.Proofs.Sec5BH
public import DrinfeldZilberPinkLowDim.Proofs.Projection
public import DrinfeldZilberPinkCurves.Defs
public import TauCeti.Order.Catenary
public import TauCeti.RingTheory.Catenary
public import TauCeti.RingTheory.Ideal.Height
public import TauCeti.RingTheory.IntegralClosure.GoingDown
public import TauCeti.RingTheory.KrullDimension.Basic
public import TauCeti.RingTheory.KrullDimension.Fiber
public import TauCeti.RingTheory.KrullDimension.Integral
public import TauCeti.RingTheory.KrullDimension.Quotient
public import TauCeti.Topology.KrullDimension.Basic
public import TauCeti.Topology.KrullDimension.ClosedCover
public import TauCeti.Topology.KrullDimension.Irreducible
public import TauCeti.Topology.KrullDimension.Local
public import TauCeti.Topology.PureDimension

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Geometry helpers for `lem:quotient` (leaf D-QUOT)

Sorry-free helpers on dimensions of images, difference varieties and stabilizers.
-/

namespace ZilberPinkCurves.QuotGeom

open MvPolynomial WeakZilberPink

section ImageDim

variable {σ τ : Type} [Finite σ] [Finite τ] {C : Type*} [Field C]

/-- The image of an irreducible set under a polynomial map has dimension at most that of the set
(`k̄[closure f(X)] ↪ k̄[X]` and Krull dimension = transcendence degree). -/
theorem varDim_image_le (P : τ → MvPolynomial σ C) {X : Set (σ → C)}
    (hX : (vanishingIdeal C X).IsPrime) : varDim (polyMap P '' X) ≤ varDim X := by
  unfold varDim
  rw [vanishingIdeal_image_polyMap]
  set I := vanishingIdeal C X
  set φ : MvPolynomial τ C →ₐ[C] MvPolynomial σ C := aeval P
  have hJ : (I.comap φ).IsPrime := Ideal.comap_isPrime φ I
  let f : (MvPolynomial τ C ⧸ I.comap φ) →ₐ[C] (MvPolynomial σ C ⧸ I) :=
    Ideal.quotientMapₐ I φ le_rfl
  have hf : Function.Injective f := Ideal.quotientMap_injective
  rw [TauCeti.ringKrullDim_eq_toNat_trdeg C, TauCeti.ringKrullDim_eq_toNat_trdeg C]
  have h := Cardinal.toNat_le_toNat (trdeg_le_of_injective f hf)
    (trdeg_lt_aleph0_of_finiteType)
  exact_mod_cast h

end ImageDim

section Prod

universe v w
variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

theorem mem_zeroLocus_span_singleton {σ : Type*} (g : MvPolynomial σ Kb) (z : σ → Kb) :
    z ∈ zeroLocus Kb (Ideal.span {g}) ↔ eval z g = 0 := by
  rw [mem_zeroLocus_iff]
  refine ⟨fun h => h g (Ideal.subset_span rfl), fun h f hf => ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hf
  simp [h]


/-- `dim (V × J) ≤ 1 + dim J` for an irreducible curve `V` (Krull's principal ideal theorem on the
slice `x_k = c_k`, whose components are the finitely many `{c'} × J`). -/
theorem varDim_prodPts_le {N : ℕ} {V J : Set (Fin N → Kb)} (hV : IsIrred V) (hd : varDim V = 1)
    (hJ : IsIrred J) : varDim (DimCoset.prodPts V J) ≤ varDim J + 1 := by
  classical
  obtain ⟨c, hc⟩ := ZilberPinkLowDim.Sec5BH.nonempty_of_irred hV
  obtain ⟨b₀, hb₀⟩ := ZilberPinkLowDim.Sec5BH.nonempty_of_irred hJ
  have hk : ∃ k, ∃ v ∈ V, v k ≠ c k := by
    by_contra hcon
    push Not at hcon
    have hsub : V ⊆ {c} := fun v hv => funext fun k => hcon k v hv
    have := varDim_mono hsub
    rw [hd, ZilberPinkLowDim.OptimalProofs.varDim_singleton] at this
    exact absurd this (by decide)
  obtain ⟨k, v, hv, hvk⟩ := hk
  set f : MvPolynomial (Fin N) Kb := X k - C (c k)
  have hf : ¬ ∀ y ∈ V, eval y f = 0 := fun h => hvk (by
    have := h v hv; simp only [f, map_sub, eval_X, eval_C] at this; exact sub_eq_zero.1 this)
  have hF := ZilberPinkLowDim.Sec9Wiring.curve_inter_finite hV hd f hf
  set F := {y | y ∈ V ∧ eval y f = 0}
  have hP := DimCoset.isIrred_prodPts hV hJ ⟨c, hc⟩ ⟨b₀, hb₀⟩
  set g : MvPolynomial (Fin N ⊕ Fin N) Kb := X (Sum.inl k) - C (c k)
  set W := DimCoset.prodPts ({c} : Set (Fin N → Kb)) J
  have hW : IsIrred W := DimCoset.isIrred_prodPts (Anomalous.isIrred_singleton c) hJ
    ⟨c, rfl⟩ ⟨b₀, hb₀⟩
  have hcl : ∀ c' : Fin N → Kb, IsZarClosed (DimCoset.prodPts ({c'} : Set (Fin N → Kb)) J) :=
    fun c' => DimCoset.isZarClosed_prodPts (Anomalous.isIrred_singleton c').1 hJ.1
  have hcomp : IsComponentOf W (DimCoset.prodPts V J ∩
      zeroLocus Kb (Ideal.span (({g} : Finset _) : Set (MvPolynomial (Fin N ⊕ Fin N) Kb)))) := by
    rw [Finset.coe_singleton]
    refine ⟨hW, fun z hz => ⟨⟨?_, hz.2⟩, ?_⟩, fun W' hW' hWW' hW'sub => ?_⟩
    · rw [show z ∘ Sum.inl = c from hz.1]; exact hc
    · rw [mem_zeroLocus_span_singleton]
      have : z (Sum.inl k) = c k := congrFun (show z ∘ Sum.inl = c from hz.1) k
      simp [g, this]
    · have hcov : W' ⊆ ⋃ c' ∈ hF.toFinset, DimCoset.prodPts ({c'} : Set (Fin N → Kb)) J := by
        intro z hz
        obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hW'sub hz
        rw [mem_zeroLocus_span_singleton] at hz3
        refine Set.mem_iUnion₂.2 ⟨z ∘ Sum.inl, ?_, rfl, hz2⟩
        rw [Set.Finite.mem_toFinset]
        refine ⟨hz1, ?_⟩
        simpa [f, g] using hz3
      obtain ⟨c', -, hc'⟩ := ZilberPinkLowDim.Proofs.Projection.irred_subset_of_subset_biUnion'
        hW' _ _ (fun c' _ => hcl c') hcov
      have hmem : Sum.elim c b₀ ∈ W := DimCoset.elim_mem_prodPts rfl hb₀
      have hcc : c = c' := by
        have := (hc' (hWW' hmem)).1
        simpa using this
      subst hcc
      exact le_antisymm hc' hWW'
  have h1 := DimCoset.varDim_le_component_add_card hP {g} hcomp
  -- `dim W = dim J`
  set Pm : Fin N ⊕ Fin N → MvPolynomial (Fin N) Kb := Sum.elim (fun i => C (c i)) X
  have hsurj : Function.Surjective (aeval Pm : MvPolynomial (Fin N ⊕ Fin N) Kb →ₐ[Kb] _) := by
    intro q
    refine ⟨rename Sum.inr q, ?_⟩
    rw [aeval_rename]
    have : Pm ∘ Sum.inr = X := rfl
    rw [this, aeval_X_left_apply]
  have hWeq : W = polyMap Pm '' J := by
    ext z
    constructor
    · rintro ⟨hz1, hz2⟩
      refine ⟨z ∘ Sum.inr, hz2, ?_⟩
      funext i
      rcases i with i | i
      · simp [polyMap, Pm, show z (Sum.inl i) = c i from congrFun (show z ∘ Sum.inl = c from hz1) i]
      · simp [polyMap, Pm]
    · rintro ⟨y, hy, rfl⟩
      refine ⟨?_, ?_⟩
      · show (fun i => polyMap Pm y (Sum.inl i)) = c
        funext i; simp [polyMap, Pm]
      · have : (fun i => polyMap Pm y (Sum.inr i)) = y := by funext i; simp [polyMap, Pm]
        show (fun i => polyMap Pm y (Sum.inr i)) ∈ J
        rw [this]; exact hy
  rw [hWeq, varDim_image_polyMap Pm hsurj] at h1
  simpa using h1

theorem eval_aeval_polyMap {N M : ℕ} (Q : Fin M → MvPolynomial (Fin N) Kb)
    (f : MvPolynomial (Fin M) Kb) (s : Fin N → Kb) :
    eval s (aeval Q f) = eval (polyMap Q s) f := by
  rw [aeval_eq_bind₁]
  show eval₂Hom (RingHom.id _) s (bind₁ Q f) = _
  rw [eval₂Hom_bind₁]
  rfl

/-- A dense subset `S` of a closed `T` (every polynomial vanishing on `S` vanishes on `T`):
a polynomial map sending `S` into `T` sends `T` into `T`. -/
theorem polyMap_mem_of_dense {N : ℕ} {S T : Set (Fin N → Kb)} (hT : IsZarClosed T)
    (hST : ∀ f : MvPolynomial (Fin N) Kb, (∀ s ∈ S, eval s f = 0) → ∀ t ∈ T, eval t f = 0)
    (Q : Fin N → MvPolynomial (Fin N) Kb) (hQ : ∀ s ∈ S, polyMap Q s ∈ T) :
    ∀ t ∈ T, polyMap Q t ∈ T := by
  intro t ht
  obtain ⟨I, rfl⟩ := hT
  rw [mem_zeroLocus_iff]
  intro f hf
  have h := hST (aeval Q f) (fun s hs => by
    rw [← (mem_zeroLocus_iff.1 (hQ s hs)) f hf, eval_aeval_polyMap]; rfl) t ht
  rw [← h, eval_aeval_polyMap]; rfl

theorem polyMap_transl {N : ℕ} (a : Fin N → Kb) (x : Fin N → Kb) :
    polyMap (fun i => X i + C (a i) : Fin N → MvPolynomial (Fin N) Kb) x = a + x := by
  funext i; simp [polyMap, add_comm]

theorem polyMap_neg {N : ℕ} (x : Fin N → Kb) :
    polyMap (fun i => -X i : Fin N → MvPolynomial (Fin N) Kb) x = -x := by
  funext i; simp [polyMap]

/-- A closed set `T` containing a dense additive subgroup `S` is an additive subgroup. -/
theorem isAlgSubgroup_of_dense {N : ℕ} {S T : Set (Fin N → Kb)} (hT : IsZarClosed T)
    (hST : ∀ f : MvPolynomial (Fin N) Kb, (∀ s ∈ S, eval s f = 0) → ∀ t ∈ T, eval t f = 0)
    (hS0 : (0 : Fin N → Kb) ∈ S) (hSsub : S ⊆ T)
    (hSadd : ∀ t ∈ T, ∀ s ∈ S, t + s ∈ T) (hSneg : ∀ s ∈ S, -s ∈ S) : IsAlgSubgroup T := by
  refine ⟨hT, hSsub hS0, fun x hx y hy => ?_, fun x hx => ?_⟩
  · have := polyMap_mem_of_dense hT hST (fun i => X i + C (x i)) (fun s hs => by
      rw [polyMap_transl]; exact hSadd x hx s hs) y hy
    rwa [polyMap_transl] at this
  · have := polyMap_mem_of_dense hT hST (fun i => -X i) (fun s hs => by
      rw [polyMap_neg]; exact hSsub (hSneg s hs)) x hx
    rwa [polyMap_neg] at this

theorem mem_transl_neg {N : ℕ} {C' : Set (Fin N → Kb)} {c x : Fin N → Kb} (hx : x ∈ C') :
    -c + x ∈ transl (-c) C' := ⟨x, hx, rfl⟩

/-- **`D_{C'}` is a surface and `Stab(C')` is finite** for an irreducible curve `C'` contained in
no translate of a one-dimensional connected algebraic subgroup (proof of `lem:quotient`, l. 386). -/
theorem diff_stab {N : ℕ} (C' : Set (Fin N → Kb)) (hC' : IsIrred C') (hd : varDim C' = 1)
    (hline : ∀ (c : Fin N → Kb) (L' : Set (Fin N → Kb)), IsConnAlgSubgroup L' → varDim L' = 1 →
      ¬ C' ⊆ transl c L') :
    varDim (diffVar C') = 2 ∧ (stabSet C').Finite := by
  classical
  obtain ⟨c₀, hc₀⟩ := ZilberPinkLowDim.Sec5BH.nonempty_of_irred hC'
  have hT : ∀ c, IsIrred (transl (-c) C') := fun c => Periodic.isIrred_transl hC' (-c)
  have hTd : ∀ c, varDim (transl (-c) C') = 1 := fun c => by rw [varDim_transl, hd]
  -- a closed irreducible curve containing a dense subgroup `S` gives a contradiction
  have key : ∀ (c : Fin N → Kb) (S : Set (Fin N → Kb)), c ∈ C' →
      (∀ f : MvPolynomial (Fin N) Kb, (∀ s ∈ S, eval s f = 0) →
        ∀ t ∈ transl (-c) C', eval t f = 0) →
      (0 : Fin N → Kb) ∈ S → S ⊆ transl (-c) C' →
      (∀ t ∈ transl (-c) C', ∀ s ∈ S, t + s ∈ transl (-c) C') → (∀ s ∈ S, -s ∈ S) → False := by
    intro c S hc hST hS0 hSsub hSadd hSneg
    have hgrp := isAlgSubgroup_of_dense (hT c).1 hST hS0 hSsub hSadd hSneg
    refine hline c _ ⟨hgrp, (hT c).2⟩ (hTd c) fun x hx => ⟨-c + x, mem_transl_neg hx, ?_⟩
    simp
  -- the difference variety
  set μ : Fin N → MvPolynomial (Fin N ⊕ Fin N) Kb := fun i => X (Sum.inl i) - X (Sum.inr i)
  set P := DimCoset.prodPts C' C'
  have hP := DimCoset.isIrred_prodPts hC' hC' ⟨c₀, hc₀⟩ ⟨c₀, hc₀⟩
  have hS0 : {z | ∃ c₁ ∈ C', ∃ c₂ ∈ C', z = c₁ - c₂} = polyMap μ '' P := by
    ext z
    constructor
    · rintro ⟨c₁, h₁, c₂, h₂, rfl⟩
      refine ⟨Sum.elim c₁ c₂, DimCoset.elim_mem_prodPts h₁ h₂, ?_⟩
      funext i; simp [polyMap, μ]
    · rintro ⟨y, ⟨h₁, h₂⟩, rfl⟩
      refine ⟨_, h₁, _, h₂, ?_⟩
      funext i; simp [polyMap, μ]
  have hprime : (vanishingIdeal Kb (polyMap μ '' P)).IsPrime := by
    rw [vanishingIdeal_image_polyMap]
    have := hP.2
    exact Ideal.comap_isPrime _ _
  have hDirr : IsIrred (diffVar C') := by
    unfold diffVar zarCl
    rw [hS0]
    exact DimCoset.isIrred_closure hprime
  have hDle : varDim (diffVar C') ≤ 2 := by
    unfold diffVar zarCl
    rw [varDim_closure, hS0]
    refine (varDim_image_le μ hP.2).trans ?_
    refine (varDim_prodPts_le hC' hd hC').trans ?_
    rw [hd]; rfl
  have hTD : ∀ c ∈ C', transl (-c) C' ⊆ diffVar C' := by
    rintro c hc _ ⟨x, hx, rfl⟩
    exact MvPolynomial.zeroLocus_vanishingIdeal_le _ ⟨x, hx, c, hc, by beta_reduce; abel⟩
  have hDclosed : IsZarClosed (diffVar C') := ⟨_, rfl⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨m, hm⟩ := Optimal.varDim_irred_nat hDirr
    rw [hm] at hDle ⊢
    have hm2 : m ≤ 2 := by exact_mod_cast hDle
    by_contra hne
    have hm1 : m ≤ 1 := by
      have : m ≠ 2 := fun h => hne (by rw [h]; rfl)
      omega
    have heq : ∀ c ∈ C', transl (-c) C' = diffVar C' := fun c hc =>
      Periodic.eq_of_subset_of_varDim_le (hT c) hDirr (hTD c hc)
        (by rw [hm, hTd]; exact_mod_cast hm1)
    refine key c₀ (diffVar C') hc₀ (fun f hf t ht => hf t ((heq c₀ hc₀) ▸ ht)) ?_ ?_ ?_ ?_
    · rw [← heq c₀ hc₀]; exact ⟨c₀, hc₀, by simp⟩
    · rw [heq c₀ hc₀]
    · intro t ht s hs
      rw [heq c₀ hc₀] at ht ⊢
      obtain ⟨a, ha, rfl⟩ := (heq c₀ hc₀).symm ▸ ht
      obtain ⟨b, hb, rfl⟩ := (heq a ha).symm ▸ hs
      rw [← heq c₀ hc₀]
      exact ⟨b, hb, by beta_reduce; abel⟩
    · intro s hs
      obtain ⟨a, ha, rfl⟩ := (heq c₀ hc₀).symm ▸ hs
      rw [← heq a ha]
      exact ⟨c₀, hc₀, by beta_reduce; abel⟩
  · by_contra hinf
    have hSsub : stabSet C' ⊆ transl (-c₀) C' := by
      intro s hs
      have : s + c₀ ∈ C' := by
        have h : transl s C' = C' := hs
        rw [← h]; exact ⟨c₀, hc₀, rfl⟩
      exact ⟨s + c₀, this, by beta_reduce; abel⟩
    have hST : ∀ f : MvPolynomial (Fin N) Kb, (∀ s ∈ stabSet C', eval s f = 0) →
        ∀ t ∈ transl (-c₀) C', eval t f = 0 := by
      intro f hf
      by_contra hne
      push Not at hne
      have hfin := ZilberPinkLowDim.Sec9Wiring.curve_inter_finite (hT c₀) (hTd c₀) f
        (fun h => by obtain ⟨t, ht, htf⟩ := hne; exact htf (h t ht))
      exact hinf (hfin.subset fun s hs => ⟨hSsub hs, hf s hs⟩)
    have hstab : ∀ s ∈ stabSet C', ∀ x ∈ C', s + x ∈ C' := by
      intro s hs x hx
      have h : transl s C' = C' := hs
      rw [← h]; exact ⟨x, hx, rfl⟩
    refine key c₀ (stabSet C') hc₀ hST ?_ hSsub ?_ ?_
    · show transl 0 C' = C'
      ext y; simp [transl]
    · rintro _ ⟨x, hx, rfl⟩ s hs
      exact ⟨s + x, hstab s hs x hx, by beta_reduce; abel⟩
    · intro s hs
      have h : transl s C' = C' := hs
      show transl (-s) C' = C'
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [← h] at hx
        obtain ⟨x', hx', rfl⟩ := hx
        simpa using hx'
      · intro hy
        exact ⟨s + y, hstab s hs y hy, by beta_reduce; abel⟩

end Prod

end ZilberPinkCurves.QuotGeom
