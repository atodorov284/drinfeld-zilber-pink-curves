module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkCurves.Infra.Stmts
public import DrinfeldZilberPinkLowDim.Proofs.Optimal
public import DrinfeldZilberPinkLowDim.Proofs.PointClosure
public import DrinfeldZilberPinkLowDim.Proofs.Quotient
public import DrinfeldZilberPinkLowDim.Infra.EndoDegree
public import DrinfeldZilberPinkCurves.Proofs.Carlitz
public import DrinfeldZilberPinkCurves.Proofs.Omega
public import DrinfeldZilberPinkLowDim.Proofs.ParamConstruction

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# `thm:main` and `cor:bm` (leaf W-MAIN of the zp-curves formalization)

Manuscript: *The Zilber-Pink Conjecture for Curves in Products of Drinfeld Modules*, release v0.1.0,
Theorem 1.1 (`thm:main`) and Corollary 1.2 (`cor:bm`), proofs at the end of Section 9.

* `main_of_deps`: `Opt(C)` is finite (`prop:omega`), so `C` has finitely many maximal atypical
  subvarieties in every special `Q ⊇ C` (`OptimalProofs.atypical_finite_proof`, [LD, Prop 4.1]).
* `cor_bm_of_deps`: see the section `CorBm` below.
-/

universe u v w z

namespace ZilberPinkCurves.Main

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- **`thm:main`** from `prop:omega`. -/
theorem main_of_deps (homega : OmegaFiniteStmt.{u, v, w, z} Fq Kb) :
    MainStmt.{u, v, w, z} Fq Kb := by
  intro Ki _ _ _ _ _ _ hP hT hPv hTv hSiu hPR hBG hBK hZO hZS G hcross C _ _ _ Cv hC hd Q hQ hCQ
  exact ZilberPinkLowDim.atypical_finite_proof G hP hT Cv hC
    (homega hP hT hPv hTv hSiu hPR hBG hBK hZO hZS G hcross C Cv hC hd) Q hQ hCQ

/-! ## `cor:bm` -/

section CorBm

variable {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]

/-- Every endomorphism of the Carlitz module over `k̄` is `𝒞_p` for some `p ∈ A`
(`E_𝒞 = k` and `A` is integrally closed). -/
theorem carlitz_endo {b : ℕ → Kb} (hb : IsMorphG (carlitz Fq Kb) (carlitz Fq Kb) b) :
    ∃ p : Polynomial Fq, b = phiAG (carlitz Fq Kb) p := by
  obtain ⟨P, hPm, hP⟩ := Infra.EndoDegree.endDiff_isIntegral (ψ := carlitz Fq Kb) rfl hb
  have hmem : b 0 ∈ endField (carlitz Fq Kb) := IntermediateField.subset_adjoin _ _ ⟨b, hb, rfl⟩
  rw [Carlitz.endField_carlitz_bot, IntermediateField.mem_bot] at hmem
  obtain ⟨f, hf⟩ := hmem
  have hfi : IsIntegral (Polynomial Fq) f := by
    refine ⟨P, hPm, ?_⟩
    apply (algebraMap (RatFunc Fq) Kb).injective
    rw [map_zero, ← hP, ← hf, Polynomial.hom_eval₂]
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp hfi
  refine ⟨p, PointClosureProof.endo_eq_of_diff hb (SubmoduleLinear.isMorphG_phiAG _ rfl p) ?_⟩
  rw [← hf, ← hp]
  exact (Invariant.phiAG_zero (φ := carlitz Fq Kb) p).symm

theorem phiAG_carlitz_zero (p : Polynomial Fq) :
    phiAG (carlitz Fq Kb) p 0 = algebraMap (RatFunc Fq) Kb (algebraMap (Polynomial Fq) (RatFunc Fq) p) :=
  Invariant.phiAG_zero (φ := carlitz Fq Kb) p

theorem polyToK_injective :
    Function.Injective (fun p : Polynomial Fq =>
      algebraMap (RatFunc Fq) Kb (algebraMap (Polynomial Fq) (RatFunc Fq) p)) :=
  (algebraMap (RatFunc Fq) Kb).injective.comp (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))

variable (G : ProdModule Fq Kb) (hφ : ∀ i, G.φ i = carlitz Fq Kb) (hℓ : G.cd.ℓ ≤ 1)
  (hG : IsNormalized G)
include hφ hℓ hG

theorem cls_eq (i j : Fin G.n) : G.cd.cls j = G.cd.cls i :=
  Fin.ext (by have := (G.cd.cls j).isLt; have := (G.cd.cls i).isLt; omega)

omit hℓ in
theorem psi_eq (i : Fin G.n) : G.cd.ψ (G.cd.cls i) = carlitz Fq Kb := (hG.2 i).symm.trans (hφ i)

omit hℓ hG in
/-- A row of `𝒞_{p_j}` read as a linear form. -/
theorem rowMap_eq_carlitzForm (lam : Fin G.cd.ℓ) (hall : ∀ j, G.cd.cls j = lam)
    (p : G.Idx lam → Polynomial Fq) (y : Fin G.n → C) :
    rowMap G (fun j => phiAG (carlitz Fq Kb) (p j)) y =
      carlitzForm (Kb := Kb) (fun j => p ⟨j, hall j⟩) y := by
  unfold rowMap carlitzForm
  exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv hall) _ _ (fun j => rfl)

/-- **No proper special subvariety contains `C`.** If no nonzero linear form vanishes on `C`,
then `C ⊄ t + H_R` for torsion `t` and `dim H_R < n`: a pivot row of `R` vanishes on `H_R`, so it
is constant and torsion on `C`, and composing with an annihilator gives a vanishing form. -/
theorem not_subset_special (Cv : Set (Fin G.n → C))
    (hnv : ∀ a : Fin G.n → Polynomial Fq, a ≠ 0 → ¬ ∀ x ∈ Cv, carlitzForm (Kb := Kb) a x = 0)
    (t : Fin G.n → C) (R : G.RelSys) (ht : IsTorsion G C t) (hR : R.dim < G.n)
    (hsub : Cv ⊆ transl t (R.specialSet C)) : False := by
  classical
  have hJ := SpecialGeneric.card_Jset R
  obtain ⟨i, hi⟩ : ∃ i, (⟨i, rfl⟩ : G.Idx (G.cd.cls i)) ∈ SpecialGeneric.piv R (G.cd.cls i) := by
    by_contra h
    push Not at h
    have : SpecialGeneric.Jset R = Finset.univ := Finset.filter_true_of_mem (fun i _ => h i)
    rw [this, Finset.card_univ, Fintype.card_fin] at hJ
    omega
  obtain ⟨b, hb, -, hbi, hc⟩ := QuotientProof.exists_pivot_row G hG R (G.cd.cls i) ⟨i, rfl⟩ hi
  have hψ := psi_eq G hφ hG i
  have hall : ∀ j, G.cd.cls j = G.cd.cls i := fun j => cls_eq G hφ hℓ hG i j
  have hbp : ∀ j, ∃ p : Polynomial Fq, b j = phiAG (carlitz Fq Kb) p := fun j =>
    carlitz_endo (hψ ▸ hb j)
  choose p hp using hbp
  have hbeq : b = fun j => phiAG (carlitz Fq Kb) (p j) := funext hp
  obtain ⟨e, he, hez⟩ := PointClosureProof.isTorsionPt_rowMap_of_isTorsion hG hb ht
  rw [hψ] at hez
  have hpi : p ⟨i, rfl⟩ ≠ 0 := by
    intro h0
    apply hbi
    rw [hp, h0, phiAG_carlitz_zero, map_zero, map_zero]
  refine hnv (fun j => e * p ⟨j, hall j⟩) ?_ ?_
  · intro h0
    have := congrFun h0 i
    simp only [Pi.zero_apply, mul_eq_zero] at this
    exact this.elim he hpi
  · intro y hy
    obtain ⟨h, hh, rfl⟩ := hsub hy
    have hrow : rowMap G b (t + h) = rowMap G b t := by
      rw [QuotientProof.rowMap_add G hb, QuotientProof.rowMap_eq_zero_of_mem G hG R hb hc hh,
        add_zero]
    have key : carlitzForm (Kb := Kb) (fun j => e * p ⟨j, hall j⟩) (t + h) =
        ZilberPink.Infra.phiEnd (carlitz Fq Kb) C e
          (carlitzForm (Kb := Kb) (fun j => p ⟨j, hall j⟩) (t + h)) := by
      unfold carlitzForm
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ZilberPink.Infra.phiEnd_apply, ZilberPink.Infra.evalAdd_phiAG_mul]
    rw [key, ← rowMap_eq_carlitzForm G hφ (G.cd.cls i) hall p, ← hbeq, hrow,
      ZilberPink.Infra.phiEnd_apply, hez]

omit hφ hℓ hG in
/-- Clearing denominators: `A`-independent `a, b` stay independent over `k`. -/
theorem ratFunc_pair {m : ℕ} {a b : Fin m → Polynomial Fq}
    (hab : LinearIndependent (Polynomial Fq) ![a, b]) (s r : RatFunc Fq)
    (h : ∀ j, s * algebraMap (Polynomial Fq) (RatFunc Fq) (a j) +
      r * algebraMap (Polynomial Fq) (RatFunc Fq) (b j) = 0) : s = 0 ∧ r = 0 := by
  have hsd : algebraMap (Polynomial Fq) (RatFunc Fq) s.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).2 s.denom_ne_zero
  have hrd : algebraMap (Polynomial Fq) (RatFunc Fq) r.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).2 r.denom_ne_zero
  have hs : algebraMap (Polynomial Fq) (RatFunc Fq) s.num =
      s * algebraMap (Polynomial Fq) (RatFunc Fq) s.denom := by
    rw [eq_comm, ← eq_div_iff hsd]
    exact (RatFunc.num_div_denom s).symm
  have hr : algebraMap (Polynomial Fq) (RatFunc Fq) r.num =
      r * algebraMap (Polynomial Fq) (RatFunc Fq) r.denom := by
    rw [eq_comm, ← eq_div_iff hrd]
    exact (RatFunc.num_div_denom r).symm
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.mp hab (s.num * r.denom) (r.num * s.denom) (by
    funext j
    apply IsFractionRing.injective (Polynomial Fq) (RatFunc Fq)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, map_add, map_mul,
      map_zero, hs, hr]
    linear_combination (algebraMap (Polynomial Fq) (RatFunc Fq) s.denom *
      algebraMap (Polynomial Fq) (RatFunc Fq) r.denom) * h j)
  rw [mul_eq_zero] at h1 h2
  refine ⟨?_, ?_⟩
  · rcases h1 with h1 | h1
    · exact RatFunc.num_eq_zero_iff.mp h1
    · exact absurd h1 r.denom_ne_zero
  · rcases h2 with h2 | h2
    · exact RatFunc.num_eq_zero_iff.mp h2
    · exact absurd h2 s.denom_ne_zero

/-- **Two independent forms vanishing at `x` give `dim ⟨x⟩ ≤ n - 2`** ([LD, Lemma 3.1(e)]:
`dim ⟨x⟩ + s(x) = n`, and the two forms give two `E`-independent vectors of `R_{x,λ}`). -/
theorem exists_special_codim_two (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq)
    (hmax : HasMaxOrders G) (x : Fin G.n → C) (a b : Fin G.n → Polynomial Fq)
    (hab : LinearIndependent (Polynomial Fq) ![a, b])
    (ha : carlitzForm (Kb := Kb) a x = 0) (hb : carlitzForm (Kb := Kb) b x = 0) :
    ∃ (t : Fin G.n → C) (R : G.RelSys), IsTorsion G C t ∧ R.dim + 2 ≤ G.n ∧
      x ∈ transl t (R.specialSet C) := by
  classical
  have ha0 : a ≠ 0 := by simpa using hab.ne_zero 0
  obtain ⟨i, -⟩ := Function.ne_iff.mp ha0
  have hall : ∀ j, G.cd.cls j = G.cd.cls i := fun j => cls_eq G hφ hℓ hG i j
  have hψ : G.cd.ψ (G.cd.cls i) = carlitz Fq Kb := psi_eq G hφ hG i
  set lam := G.cd.cls i with hlam
  let pK : Polynomial Fq → Kb := fun p =>
    algebraMap (RatFunc Fq) Kb (algebraMap (Polynomial Fq) (RatFunc Fq) p)
  have hpE : ∀ p, pK p ∈ G.E lam := fun p =>
    IntermediateField.algebraMap_mem _ (algebraMap (Polynomial Fq) (RatFunc Fq) p)
  have hβE : ∀ j : G.Idx lam, G.β j.1 ∈ G.E lam := fun j => PointClosureProof.beta_mem_E hG j
  let vec : (Fin G.n → Polynomial Fq) → G.Idx lam → G.E lam := fun a j =>
    (⟨pK (a j.1), hpE _⟩ : G.E lam) / ⟨G.β j.1, hβE j⟩
  have hvec : ∀ (a : Fin G.n → Polynomial Fq) (j : G.Idx lam),
      ((vec a j : G.E lam) : Kb) * G.β j.1 = pK (a j.1) := fun a j => by
    simp only [vec, IntermediateField.coe_div]
    exact div_mul_cancel₀ _ (G.β_ne_zero j.1)
  have hmem : ∀ a' : Fin G.n → Polynomial Fq, carlitzForm (Kb := Kb) a' x = 0 →
      vec a' ∈ (PointClosureProof.Ry G C x).R lam := by
    intro a' ha'
    refine Submodule.subset_span ?_
    refine ⟨fun j => phiAG (G.cd.ψ lam) (a' j.1),
      fun j => SubmoduleLinear.isMorphG_phiAG _ (G.cd.ψ_s lam) _, ?_, ?_⟩
    · funext j
      show phiAG (G.cd.ψ lam) (a' j.1) 0 = ((vec a' j : G.E lam) : Kb) * G.β j.1
      rw [hvec]
      exact Invariant.phiAG_zero (φ := G.cd.ψ lam) (a' j.1)
    · have h0 : rowMap G (fun j : G.Idx lam => phiAG (G.cd.ψ lam) (a' j.1)) x = 0 := by
        rw [hψ, rowMap_eq_carlitzForm G hφ lam hall (fun j => a' j.1) x]
        exact ha'
      rw [h0]
      exact PointClosureProof.isTorsionPt_zero
  have hli : LinearIndependent (G.E lam) ![vec a, vec b] := by
    refine LinearIndependent.pair_iff.mpr fun s r hsr => ?_
    have hsE : (s : Kb) ∈ endField (carlitz Fq Kb) := hψ ▸ s.2
    have hrE : (r : Kb) ∈ endField (carlitz Fq Kb) := hψ ▸ r.2
    rw [Carlitz.endField_carlitz_bot, IntermediateField.mem_bot] at hsE hrE
    obtain ⟨s', hs'⟩ := hsE
    obtain ⟨r', hr'⟩ := hrE
    have key := ratFunc_pair hab s' r' (fun j => by
      apply (algebraMap (RatFunc Fq) Kb).injective
      have hj := congrFun hsr ⟨j, hall j⟩
      have hj' := congrArg (fun e : G.E lam => (e : Kb) * G.β j) hj
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        IntermediateField.coe_add, IntermediateField.coe_mul, IntermediateField.coe_zero,
        zero_mul, add_mul, mul_assoc, hvec] at hj'
      simp only [map_add, map_mul, map_zero, hs', hr']
      exact hj')
    refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · rw [← hs', key.1, map_zero]; rfl
    · rw [← hr', key.2, map_zero]; rfl
  have h2 : 2 ≤ Module.finrank (G.E lam) ((PointClosureProof.Ry G C x).R lam) := by
    have hle : Submodule.span (G.E lam) (Set.range ![vec a, vec b]) ≤
        (PointClosureProof.Ry G C x).R lam := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      fin_cases k
      · exact hmem a ha
      · exact hmem b hb
    have := Submodule.finrank_mono hle
    rwa [finrank_span_eq_card hli, Fintype.card_fin] at this
  have hs : 2 ≤ sTot G C x := by
    rw [← PointClosureProof.sDeg_eq hG lam x] at h2
    exact h2.trans (Finset.single_le_sum (f := fun l => sDeg G C l x)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ lam))
  have hpc := (PointClosureProof.normalized_point_closure_proof G hP hT hG hmax x).2.1
  obtain ⟨t, R, ht, hRd, hsub⟩ := OptimalProofs.specialDim_spec G ({x} : Set (Fin G.n → C))
  exact ⟨t, R, ht, by omega, hsub rfl⟩

omit hφ hℓ hG in
/-- Adapted from `ZilberPinkCurves.Omega.isComponentOf_of_divisor` (over `Ω` instead of `k̄`). -/
theorem isComponentOf_of_divisor' {m : ℕ} {X D M : Set (Fin m → C)} (hX : IsIrred X)
    (hD : IsZarClosed D) (hXD : ¬ X ⊆ D) (hM : IsIrred M) (hMX : M ⊆ X) (hMD : M ⊆ D)
    (hdim : varDim X ≤ varDim M + 1) : IsComponentOf M (X ∩ D) := by
  refine ⟨hM, Set.subset_inter hMX hMD, fun E hE hME hEsub => ?_⟩
  by_contra hne
  have hEX : E ≠ X := fun h => hXD (h ▸ hEsub.trans Set.inter_subset_right)
  have h1 := ZilberPink.Infra.varDim_lt_of_ssubset hE hX
    (ssubset_of_subset_of_ne (hEsub.trans Set.inter_subset_left) hEX)
  have h2 := ZilberPink.Infra.varDim_lt_of_ssubset hM hE
    (ssubset_of_subset_of_ne hME (Ne.symm hne))
  obtain ⟨a, ha⟩ := ZilberPink.Infra.varDim_irred_nat hX
  obtain ⟨b, hb⟩ := ZilberPink.Infra.varDim_irred_nat hE
  obtain ⟨c, hc⟩ := ZilberPink.Infra.varDim_irred_nat hM
  rw [ha, hb] at h1
  rw [hb, hc] at h2
  rw [ha, hc] at hdim
  have : b < a := by exact_mod_cast h1
  have : c < b := by exact_mod_cast h2
  have : a ≤ c + 1 := by exact_mod_cast hdim
  omega

/-- **`{x}` is maximal atypical in `G`.** -/
theorem isMaxAtypical_singleton (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq)
    (hmax : HasMaxOrders G) (Cv : Set (Fin G.n → C)) (hC : IsIrred Cv) (hd : varDim Cv = 1)
    (hnv : ∀ a : Fin G.n → Polynomial Fq, a ≠ 0 → ¬ ∀ x ∈ Cv, carlitzForm (Kb := Kb) a x = 0)
    (x : Fin G.n → C) (hx : x ∈ Cv) (a b : Fin G.n → Polynomial Fq)
    (hab : LinearIndependent (Polynomial Fq) ![a, b])
    (ha : carlitzForm (Kb := Kb) a x = 0) (hb : carlitzForm (Kb := Kb) b x = 0) :
    IsMaxAtypical G C Set.univ Cv {x} := by
  obtain ⟨t, R, ht, hR, hxS⟩ := exists_special_codim_two G hφ hℓ hG hP hT hmax x a b hab ha hb
  have huniv : varDim (Set.univ : Set (Fin G.n → C)) = (G.n : WithBot ℕ∞) :=
    ParamConstr.varDim_univ
  refine ⟨⟨t, R, ht, isComponentOf_of_divisor' hC
    (ZilberPink.Infra.isZarClosed_transl t (SpecialGeneric.specialSet_isZarClosed C R))
    (fun hsub => not_subset_special G hφ hℓ hG Cv hnv t R ht (by omega) hsub)
    (Anomalous.isIrred_singleton x) (Set.singleton_subset_iff.2 hx)
    (Set.singleton_subset_iff.2 hxS) (by rw [hd, OptimalProofs.varDim_singleton, zero_add]), ?_⟩,
    ?_⟩
  · rw [hd, OptimalProofs.varDim_singleton, huniv, zero_add]
    exact_mod_cast (show 1 + R.dim < G.n by omega)
  · rintro W' ⟨t', R', ht', hcomp, hineq⟩ hxW'
    have hW'irr := hcomp.1
    have hW'sub := hcomp.2.1
    by_cases hWC : W' = Cv
    · exfalso
      rw [hWC, hd, huniv] at hineq
      have hlt : 1 + R'.dim < 1 + G.n := by exact_mod_cast hineq
      exact not_subset_special G hφ hℓ hG Cv hnv t' R' ht' (by omega)
        (fun y hy => (hW'sub (hWC ▸ hy)).2)
    · by_contra hne
      have h1 := ZilberPink.Infra.varDim_lt_of_ssubset hW'irr hC
        (ssubset_of_subset_of_ne (fun y hy => (hW'sub hy).1) hWC)
      have h2 := ZilberPink.Infra.varDim_lt_of_ssubset (Anomalous.isIrred_singleton x) hW'irr
        (ssubset_of_subset_of_ne hxW' (Ne.symm hne))
      obtain ⟨k, hk⟩ := ZilberPink.Infra.varDim_irred_nat hW'irr
      rw [hk, hd] at h1
      rw [hk, OptimalProofs.varDim_singleton] at h2
      have : k < 1 := by exact_mod_cast h1
      have : 0 < k := by exact_mod_cast h2
      omega

/-- The core of `cor:bm` for `G = 𝒞^n`, given finiteness of the maximal atypical subvarieties. -/
theorem cor_bm_core (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq)
    (hmax : HasMaxOrders G) (Cv : Set (Fin G.n → C)) (hC : IsIrred Cv) (hd : varDim Cv = 1)
    (hnv : ∀ a : Fin G.n → Polynomial Fq, a ≠ 0 → ¬ ∀ x ∈ Cv, carlitzForm (Kb := Kb) a x = 0)
    (hfin : {W | IsMaxAtypical G C Set.univ Cv W}.Finite) :
    {x | x ∈ Cv ∧ ∃ a b : Fin G.n → Polynomial Fq, LinearIndependent (Polynomial Fq) ![a, b] ∧
      carlitzForm (Kb := Kb) a x = 0 ∧ carlitzForm (Kb := Kb) b x = 0}.Finite := by
  refine (hfin.preimage Set.singleton_injective.injOn).subset ?_
  rintro x ⟨hx, a, b, hab, ha, hb⟩
  exact isMaxAtypical_singleton G hφ hℓ hG hP hT hmax Cv hC hd hnv x hx a b hab ha hb

end CorBm

/-- **`cor:bm`** from `thm:main` and `carlitz_power`. No cross-isogeny hypothesis: `𝒞^n` has
`ℓ ≤ 1`, so `CrossHyp` holds by its first disjunct. -/
theorem cor_bm_of_deps (hmain : MainStmt.{u, v, w, z} Fq Kb) (hcar : CarlitzPowerStmt Fq Kb) :
    CorBmStmt.{u, v, w, z} Fq Kb := by
  intro Ki _ _ _ _ _ _ hP hT hPv hTv hSiu hPR hBG hBK hZO hZS C _ _ _ n Cv hC hd hnv
  obtain ⟨G, hGn, hφ, hℓ, hG, hmax⟩ := hcar n
  subst hGn
  refine cor_bm_core G hφ hℓ hG hP hT hmax Cv hC hd hnv ?_
  have hQ : IsSpecialVar G C Set.univ := by
    refine ⟨0, RelSys.lieAll, ⟨1, one_ne_zero, ?_⟩, ?_⟩
    · funext i
      exact ZilberPink.Infra.evalAdd_phiAG_zero _ C 1
    · rw [SpecialGeneric.specialSet_lieAll C]
      ext y
      simp [transl]
  exact hmain hP hT hPv hTv hSiu hPR hBG hBK hZO hZS G (Or.inl hℓ) C Cv hC hd Set.univ hQ
    (Set.subset_univ _)

end

end ZilberPinkCurves.Main
