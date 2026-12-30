module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkLowDim.Proofs.Sec5DeltaLmul
public import DrinfeldZilberPinkLowDim.Proofs.Sec5PosN1
public import DrinfeldZilberPinkLowDim.Proofs.GaloisBase
public import DrinfeldZilberPinkLowDim.Proofs.PointClosure
public import DrinfeldZilberPinkLowDim.Proofs.ZL6
public import DrinfeldZilberPinkLowDim.Infra.ThetaAlg
public import DrinfeldZilberPinkLowDim.Proofs.Sec5PosCurves
public import DrinfeldZilberPinkCurves.Infra.Hnorm

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Arithmetic of `ψ_{λ,c}` (`psiEnd`) for `thm:bdfin`

`psiEnd G λ c z = ψ_{λ,c}(z)` for `c ∈ B_λ` given by its differential: additive in `z` and in `c`,
multiplicative (`ψ_{cc'} = ψ_c ∘ ψ_{c'}`), commutes with `ψ_a`, preserves torsion.
-/

universe v w

namespace ZilberPinkCurves.BdFinPsi

open DenisAxSchanuel WeakZilberPink ZilberPinkLowDim ZilberPinkLowDim.Sec5

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb) (lam : Fin G.cd.ℓ)

theorem supp {c : Kb} (hc : c ∈ endDiffs (G.cd.ψ lam)) :
    ∃ B, ∀ i, B < i → endoOf G lam c i = 0 := by
  obtain ⟨-, -, hB, -⟩ := (Sec5PolarProof.endoOf_spec G lam hc).1
  exact hB

/-- `ψ_c` as an additive map. -/
def hom {c : Kb} (hc : c ∈ endDiffs (G.cd.ψ lam)) : Kb →+ Kb :=
  PointClosureProof.evalAddHom (Fq := Fq) (C := Kb) (supp G lam hc)

theorem hom_apply {c : Kb} (hc : c ∈ endDiffs (G.cd.ψ lam)) (z : Kb) :
    hom G lam hc z = psiEnd G lam c z := rfl

theorem add_pt {c : Kb} (hc : c ∈ endDiffs (G.cd.ψ lam)) (y z : Kb) :
    psiEnd G lam c (y + z) = psiEnd G lam c y + psiEnd G lam c z :=
  (hom G lam hc).map_add y z

theorem sub_pt {c : Kb} (hc : c ∈ endDiffs (G.cd.ψ lam)) (y z : Kb) :
    psiEnd G lam c (y - z) = psiEnd G lam c y - psiEnd G lam c z :=
  (hom G lam hc).map_sub y z

theorem zero_pt (c : Kb) : psiEnd G lam c 0 = 0 :=
  QuotientProof.evalAdd_zero_right _

theorem sum_pt {c : Kb} (hc : c ∈ endDiffs (G.cd.ψ lam)) {ι : Type*} (s : Finset ι)
    (z : ι → Kb) : psiEnd G lam c (∑ i ∈ s, z i) = ∑ i ∈ s, psiEnd G lam c (z i) :=
  map_sum (hom G lam hc) z s

theorem zero_coef (z : Kb) : psiEnd G lam 0 z = 0 := by
  unfold psiEnd
  rw [Sec5PosN1.endoOf_zero]
  unfold evalAdd
  simp

theorem one_coef (z : Kb) : psiEnd G lam 1 z = z := by
  unfold psiEnd
  rw [Sec5PosN1.endoOf_one]
  exact ZL6.evalAdd_addIdG (Fq := Fq) z

theorem add_coef {c c' : Kb} (hc : c ∈ endDiffs (G.cd.ψ lam)) (hc' : c' ∈ endDiffs (G.cd.ψ lam))
    (z : Kb) : psiEnd G lam (c + c') z = psiEnd G lam c z + psiEnd G lam c' z := by
  unfold psiEnd
  rw [Sec5PolarProof.endoOf_add G lam hc hc']
  exact PointClosureProof.evalAdd_add_coeff (supp G lam hc) (supp G lam hc') z

theorem sum_mem_endDiffs {ι : Type*} (s : Finset ι) (c : ι → Kb)
    (hc : ∀ i ∈ s, c i ∈ endDiffs (G.cd.ψ lam)) : ∑ i ∈ s, c i ∈ endDiffs (G.cd.ψ lam) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Sec5PosN1.zero_mem_endDiffs' G lam
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact TwoIneqB.add_mem_endDiffs G lam (hc a (Finset.mem_insert_self _ _))
      (ih fun i hi => hc i (Finset.mem_insert_of_mem hi))

theorem sum_coef {ι : Type*} (s : Finset ι) (c : ι → Kb) (hc : ∀ i ∈ s, c i ∈ endDiffs (G.cd.ψ lam))
    (z : Kb) : psiEnd G lam (∑ i ∈ s, c i) z = ∑ i ∈ s, psiEnd G lam (c i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_coef]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      add_coef G lam (hc a (Finset.mem_insert_self _ _))
        (sum_mem_endDiffs G lam s c fun i hi => hc i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hc i (Finset.mem_insert_of_mem hi)]

theorem mul_coef {c c' : Kb} (hc : c ∈ endDiffs (G.cd.ψ lam)) (hc' : c' ∈ endDiffs (G.cd.ψ lam))
    (z : Kb) : psiEnd G lam (c * c') z = psiEnd G lam c (psiEnd G lam c' z) := by
  unfold psiEnd
  rw [(DeltaLmul.endDiffs_mul G lam hc hc').2]
  exact PointClosureProof.evalAdd_addCompG' (supp G lam hc) (supp G lam hc') z

theorem psiAct_comm {c : Kb} (hc : c ∈ endDiffs (G.cd.ψ lam)) (a : Polynomial Fq) (z : Kb) :
    psiEnd G lam c (psiAct (G.cd.ψ lam) a z) = psiAct (G.cd.ψ lam) a (psiEnd G lam c z) :=
  evalAdd_comm_phiAG_self _ (G.cd.ψ_s lam) (Sec5PolarProof.endoOf_spec G lam hc).1 a z

theorem torsion {c : Kb} (hc : c ∈ endDiffs (G.cd.ψ lam)) {z : Kb}
    (hz : IsTorsionPt (C := Kb) (G.cd.ψ lam) z) :
    IsTorsionPt (C := Kb) (G.cd.ψ lam) (psiEnd G lam c z) :=
  PointClosureProof.isTorsionPt_evalAdd (G.cd.ψ_s lam) (Sec5PolarProof.endoOf_spec G lam hc).1 hz

/-- Clearing denominators of finitely many elements of `E_λ`. -/
theorem exists_clear_fin (hmax : HasMaxOrders G) {ι : Type*} [Fintype ι] (g : ι → G.E lam) :
    ∃ a : Polynomial Fq, a ≠ 0 ∧ ∀ i, polyToK a * (g i : Kb) ∈ endDiffs (G.cd.ψ lam) := by
  classical
  choose a ha hag using fun i => Sec5.ThetaAlg.exists_clear G hmax (g i)
  refine ⟨∏ i, a i, Finset.prod_ne_zero_iff.2 fun i _ => ha i, fun i => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul, mul_comm (polyToK (a i)),
    mul_assoc]
  exact Sec5PosCurves.polyToK_mul_mem_endDiffs G (hag i) _

/-- **Rank bound.** Elements of the `B_λ`-span of `S` that are `B_λ`-independent modulo torsion
number at most `#S`. -/
theorem rank_le_card (hmax : HasMaxOrders G) (S : Finset Kb) {t : ℕ} (w : Fin t → Kb)
    (hw : ∀ l, w l ∈ bSpan G lam S)
    (hind : ∀ b : Fin t → Kb, (∀ l, b l ∈ endDiffs (G.cd.ψ lam)) →
      IsTorsionPt (C := Kb) (G.cd.ψ lam) (∑ l, psiEnd G lam (b l) (w l)) → b = 0) :
    t ≤ S.card := by
  classical
  choose c hc hwc using hw
  let v : Fin t → (S → G.E lam) := fun l s =>
    ⟨c l s, ParamConstr.endDiffs_subset_endField _ (hc l s)⟩
  have hli : LinearIndependent (G.E lam) v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    obtain ⟨a, ha, hag⟩ := exists_clear_fin G lam hmax g
    have hb : ∀ l, polyToK a * (g l : Kb) ∈ endDiffs (G.cd.ψ lam) := hag
    have hcoord : ∀ s : S, ∑ l, (g l : Kb) * c l s = 0 := by
      intro s
      have := congrArg (fun f => ((f s : G.E lam) : Kb)) hg
      simpa [v] using this
    have hzero : ∑ l, psiEnd G lam (polyToK a * (g l : Kb)) (w l) = 0 := by
      have h1 : ∀ l, psiEnd G lam (polyToK a * (g l : Kb)) (w l) =
          ∑ s, psiEnd G lam (polyToK a * (g l : Kb) * c l s) s := by
        intro l
        rw [hwc l, sum_pt G lam (hb l)]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [mul_coef G lam (hb l) (hc l s)]
      rw [Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_comm]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [← sum_coef G lam _ _ (fun l _ => (DeltaLmul.endDiffs_mul G lam (hb l) (hc l s)).1)]
      have : ∑ l, polyToK a * (g l : Kb) * c l s = 0 := by
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum, hcoord s, mul_zero]
      rw [this, zero_coef]
    have h0 := hind _ hb (by rw [hzero]; exact PointClosureProof.isTorsionPt_zero)
    intro l
    have := congrFun h0 l
    simp only [Pi.zero_apply, mul_eq_zero] at this
    rcases this with h | h
    · exact absurd h (Sec5.ThetaAlg.polyToK_ne_zero ha)
    · exact Subtype.ext (by simpa using h)
  have := hli.fintype_card_le_finrank
  simpa [Module.finrank_fintype_fun_eq_card] using this

theorem neg_coef {c : Kb} (hc : c ∈ endDiffs (G.cd.ψ lam)) (z : Kb) :
    psiEnd G lam (-c) z = -psiEnd G lam c z := by
  have h := add_coef G lam hc (Hnorm.endDiffs_neg G lam c hc) z
  rw [add_neg_cancel, zero_coef] at h
  linear_combination -h

theorem sub_coef {c c' : Kb} (hc : c ∈ endDiffs (G.cd.ψ lam)) (hc' : c' ∈ endDiffs (G.cd.ψ lam))
    (z : Kb) : psiEnd G lam (c - c') z = psiEnd G lam c z - psiEnd G lam c' z := by
  rw [sub_eq_add_neg, add_coef G lam hc (Hnorm.endDiffs_neg G lam c' hc'), neg_coef G lam hc',
    sub_eq_add_neg]

theorem polyToK_mem (a : Polynomial Fq) : polyToK a ∈ endDiffs (G.cd.ψ lam) :=
  ParamConstr.polyToK_mem_endDiffs _ (G.cd.ψ_s lam) a

theorem psiAct_eq (a : Polynomial Fq) (z : Kb) :
    psiAct (G.cd.ψ lam) a z = psiEnd G lam (polyToK a) z := by
  unfold psiEnd psiAct
  rw [Sec5.ThetaAlg.endoOf_polyToK]

theorem mul_mem {c c' : Kb} (hc : c ∈ endDiffs (G.cd.ψ lam)) (hc' : c' ∈ endDiffs (G.cd.ψ lam)) :
    c * c' ∈ endDiffs (G.cd.ψ lam) := (DeltaLmul.endDiffs_mul G lam hc hc').1

theorem sub_mem {c c' : Kb} (hc : c ∈ endDiffs (G.cd.ψ lam)) (hc' : c' ∈ endDiffs (G.cd.ψ lam)) :
    c - c' ∈ endDiffs (G.cd.ψ lam) := by
  rw [sub_eq_add_neg]
  exact TwoIneqB.add_mem_endDiffs G lam hc (Hnorm.endDiffs_neg G lam c' hc')

/-- **Substitution.** If `ψ_a(y_s) ≡ ∑_l ψ_{b_{s,l}}(w_l)` modulo torsion, then for `d_s ∈ B`,
`ψ_a(∑_s ψ_{d_s}(y_s)) ≡ ∑_l ψ_{∑_s d_s b_{s,l}}(w_l)` modulo torsion. -/
theorem subst {κ : Type*} [Fintype κ] {t : ℕ} (a : Polynomial Fq) (w : Fin t → Kb) (y : κ → Kb)
    (b : κ → Fin t → Kb) (hb : ∀ s l, b s l ∈ endDiffs (G.cd.ψ lam))
    (hrep : ∀ s, IsTorsionPt (C := Kb) (G.cd.ψ lam)
      (psiAct (G.cd.ψ lam) a (y s) - ∑ l, psiEnd G lam (b s l) (w l)))
    (d : κ → Kb) (hd : ∀ s, d s ∈ endDiffs (G.cd.ψ lam)) :
    IsTorsionPt (C := Kb) (G.cd.ψ lam)
      (psiAct (G.cd.ψ lam) a (∑ s, psiEnd G lam (d s) (y s)) -
        ∑ l, psiEnd G lam (∑ s, d s * b s l) (w l)) := by
  have hp := polyToK_mem G lam a
  have key : psiAct (G.cd.ψ lam) a (∑ s, psiEnd G lam (d s) (y s)) -
      ∑ l, psiEnd G lam (∑ s, d s * b s l) (w l) =
      ∑ s, psiEnd G lam (d s)
        (psiAct (G.cd.ψ lam) a (y s) - ∑ l, psiEnd G lam (b s l) (w l)) := by
    rw [psiAct_eq, sum_pt G lam hp]
    simp_rw [sub_pt G lam (hd _), sum_pt G lam (hd _), psiAct_eq,
      ← mul_coef G lam hp (hd _), ← mul_coef G lam (hd _) (hb _ _), mul_comm (polyToK a) (d _),
      mul_coef G lam (hd _) hp]
    rw [Finset.sum_sub_distrib]
    congr 1
    simp_rw [sum_coef G lam _ _ (fun s _ => mul_mem G lam (hd s) (hb s _))]
    exact Finset.sum_comm
  rw [key]
  refine Finset.sum_induction _ (fun z => IsTorsionPt (C := Kb) (G.cd.ψ lam) z)
    (fun _ _ => PointClosureProof.isTorsionPt_add) PointClosureProof.isTorsionPt_zero
    fun s _ => torsion G lam (hd s) (hrep s)

/-- **Coefficient comparison.** If `∑_l ψ_{e_l}(w_l)` is torsion with `e_l ∈ B`, then the `e_l` are
the differences of the representing coefficients. Packaged: from `ψ_a(z) ≡ ∑_l ψ_{e_l}(w_l)` and
`ψ_a(z) ≡ ∑_l ψ_{e'_l}(w_l)` modulo torsion, `e = e'`. -/
theorem coef_unique {t : ℕ} (w : Fin t → Kb)
    (hind : ∀ b : Fin t → Kb, (∀ l, b l ∈ endDiffs (G.cd.ψ lam)) →
      IsTorsionPt (C := Kb) (G.cd.ψ lam) (∑ l, psiEnd G lam (b l) (w l)) → b = 0)
    (z : Kb) (e e' : Fin t → Kb) (he : ∀ l, e l ∈ endDiffs (G.cd.ψ lam))
    (he' : ∀ l, e' l ∈ endDiffs (G.cd.ψ lam))
    (h1 : IsTorsionPt (C := Kb) (G.cd.ψ lam) (z - ∑ l, psiEnd G lam (e l) (w l)))
    (h2 : IsTorsionPt (C := Kb) (G.cd.ψ lam) (z - ∑ l, psiEnd G lam (e' l) (w l))) : e = e' := by
  have h := hind (fun l => e' l - e l) (fun l => sub_mem G lam (he' l) (he l)) (by
    have : ∑ l, psiEnd G lam (e' l - e l) (w l) =
        (z - ∑ l, psiEnd G lam (e l) (w l)) + -(z - ∑ l, psiEnd G lam (e' l) (w l)) := by
      simp_rw [sub_coef G lam (he' _) (he _)]
      rw [Finset.sum_sub_distrib]; ring
    rw [this]
    exact PointClosureProof.isTorsionPt_add h1 (PointClosureProof.isTorsionPt_neg h2))
  funext l
  have := congrFun h l
  simp only [Pi.zero_apply, sub_eq_zero] at this
  exact this.symm

/-- **Every generator occurs.** With `w_l` in the `B_λ`-span of the `y_s`, independent modulo
torsion, and `ψ_a(y_s) ≡ ∑_l ψ_{b_{s,l}}(w_l)` (`a ≠ 0`), each `l` has some `b_{s,l} ≠ 0`. -/
theorem col_ne_zero {κ : Type*} [Fintype κ] [DecidableEq Kb] {t : ℕ} (a : Polynomial Fq)
    (ha : a ≠ 0) (w : Fin t → Kb) (y : κ → Kb)
    (hw : ∀ l, w l ∈ bSpan G lam (Finset.univ.image y))
    (hind : ∀ b : Fin t → Kb, (∀ l, b l ∈ endDiffs (G.cd.ψ lam)) →
      IsTorsionPt (C := Kb) (G.cd.ψ lam) (∑ l, psiEnd G lam (b l) (w l)) → b = 0)
    (b : κ → Fin t → Kb) (hb : ∀ s l, b s l ∈ endDiffs (G.cd.ψ lam))
    (hrep : ∀ s, IsTorsionPt (C := Kb) (G.cd.ψ lam)
      (psiAct (G.cd.ψ lam) a (y s) - ∑ l, psiEnd G lam (b s l) (w l)))
    (l₀ : Fin t) : ∃ s, b s l₀ ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨c, hc, hwc⟩ := hw l₀
  have hi : ∀ u : (Finset.univ.image y : Finset Kb), ∃ s, y s = u := fun u => by
    obtain ⟨s, -, hs⟩ := Finset.mem_image.1 u.2; exact ⟨s, hs⟩
  choose i hi using hi
  have hsub := subst G lam a w (fun u : (Finset.univ.image y : Finset Kb) => (u : Kb))
    (fun u l => b (i u) l) (fun u l => hb _ l)
    (fun u => by simpa [hi u] using hrep (i u)) c hc
  rw [← hwc] at hsub
  have hp := polyToK_mem G lam a
  let e : Fin t → Kb := fun l => if l = l₀ then polyToK a else 0
  have he : ∀ l, e l ∈ endDiffs (G.cd.ψ lam) := fun l => by
    by_cases h : l = l₀
    · simp [e, h, hp]
    · simp [e, h, Sec5PosN1.zero_mem_endDiffs' G lam]
  have h1 : IsTorsionPt (C := Kb) (G.cd.ψ lam)
      (psiAct (G.cd.ψ lam) a (w l₀) - ∑ l, psiEnd G lam (e l) (w l)) := by
    have : ∑ l, psiEnd G lam (e l) (w l) = psiAct (G.cd.ψ lam) a (w l₀) := by
      rw [Finset.sum_eq_single l₀]
      · simp [e, psiAct_eq]
      · intro l _ hl; simp [e, hl, zero_coef]
      · simp
    rw [this, sub_self]; exact PointClosureProof.isTorsionPt_zero
  have heq := coef_unique G lam w hind _ e _ he
    (fun l => sum_mem_endDiffs G lam _ _ fun u _ => mul_mem G lam (hc u) (hb _ l)) h1 hsub
  have := congrFun heq l₀
  simp only [e, if_pos rfl, hcon, mul_zero, Finset.sum_const_zero] at this
  exact Sec5.ThetaAlg.polyToK_ne_zero ha this

end

end ZilberPinkCurves.BdFinPsi
