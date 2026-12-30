module

public import DrinfeldZilberPinkCurves.Infra.ReducedBasis
public import DrinfeldZilberPinkLowDim.Proofs.Sec9Wiring

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# The `B_λ`-module `P = bSpan S` in coordinates (`cor:reduced`)

1. `exists_basis`: a maximal family `u_1, …, u_t ∈ P` independent modulo torsion (`t ≤ #S`) and
   `a_1 ∈ A ∖ 0` with `ψ_{a_1}(P) ⊆ ∑_l B u_l` modulo torsion.
2. `exists_delta`: `ĥ ≥ δ > 0` on the non-torsion points of `P` (Northcott over a field of
   definition).
3. `IsCoord z x`: `x ∈ E_λ^t` is the coordinate vector of `z ∈ P`, i.e. `ψ_{a_1} z ≡ ∑ ψ_{a_1 x_l} u_l`.
-/

universe v w

namespace ZilberPinkCurves.ReducedCor

open DenisAxSchanuel WeakZilberPink ZilberPinkLowDim ZilberPinkLowDim.Sec5 ReducedHt ReducedBasis
open scoped Matrix

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable {G : ProdModule Fq Kb} {lam : Fin G.cd.ℓ}

/-! ## The span -/

theorem zero_mem' : (0 : Kb) ∈ endDiffs (G.cd.ψ lam) := Sec5PosN1.zero_mem_endDiffs' G lam

theorem one_mem' : (1 : Kb) ∈ endDiffs (G.cd.ψ lam) := by
  simpa using BdFinPsi.polyToK_mem G lam 1

theorem bSpan_zero (S : Finset Kb) : (0 : Kb) ∈ bSpan G lam S :=
  ⟨fun _ => 0, fun _ => zero_mem', by simp [BdFinPsi.zero_coef]⟩

theorem bSpan_add {S : Finset Kb} {z z' : Kb} (hz : z ∈ bSpan G lam S) (hz' : z' ∈ bSpan G lam S) :
    z + z' ∈ bSpan G lam S := by
  obtain ⟨c, hc, rfl⟩ := hz
  obtain ⟨c', hc', rfl⟩ := hz'
  refine ⟨fun s => c s + c' s, fun s => TwoIneqB.add_mem_endDiffs G lam (hc s) (hc' s), ?_⟩
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => (BdFinPsi.add_coef G lam (hc s) (hc' s) _).symm

theorem bSpan_psiEnd {S : Finset Kb} {e z : Kb} (he : e ∈ endDiffs (G.cd.ψ lam))
    (hz : z ∈ bSpan G lam S) : psiEnd G lam e z ∈ bSpan G lam S := by
  obtain ⟨c, hc, rfl⟩ := hz
  refine ⟨fun s => e * c s, fun s => BdFinPsi.mul_mem G lam he (hc s), ?_⟩
  rw [BdFinPsi.sum_pt G lam he]
  exact Finset.sum_congr rfl fun s _ => (BdFinPsi.mul_coef G lam he (hc s) _).symm

theorem bSpan_mem {S : Finset Kb} {s : Kb} (hs : s ∈ S) : s ∈ bSpan G lam S := by
  classical
  refine ⟨fun s' => if (s' : Kb) = s then 1 else 0, fun s' => by
    show (if (s' : Kb) = s then (1 : Kb) else 0) ∈ _
    split_ifs
    · exact one_mem'
    · exact zero_mem', ?_⟩
  rw [Finset.sum_eq_single ⟨s, hs⟩]
  · simp [BdFinPsi.one_coef]
  · intro b _ hb
    have : (b : Kb) ≠ s := fun h => hb (Subtype.ext h)
    simp [this, BdFinPsi.zero_coef]
  · simp

theorem torsion_of_psiEnd {c : Kb} (hc : c ∈ endDiffs (G.cd.ψ lam)) (hc0 : c ≠ 0) {z : Kb}
    (h : IsTorsionPt (C := Kb) (G.cd.ψ lam) (psiEnd G lam c z)) :
    IsTorsionPt (C := Kb) (G.cd.ψ lam) z :=
  PointClosureProof.isTorsionPt_of_evalAdd (G.cd.ψ_s lam) (Sec5PolarProof.endoOf_spec G lam hc).1
    (by rw [(Sec5PolarProof.endoOf_spec G lam hc).2]; exact hc0) h

theorem torsion_of_psiAct {a : Polynomial Fq} (ha : a ≠ 0) {z : Kb}
    (h : IsTorsionPt (C := Kb) (G.cd.ψ lam) (psiAct (G.cd.ψ lam) a z)) :
    IsTorsionPt (C := Kb) (G.cd.ψ lam) z := by
  rw [BdFinPsi.psiAct_eq] at h
  exact torsion_of_psiEnd (BdFinPsi.polyToK_mem G lam a) (Sec5.ThetaAlg.polyToK_ne_zero ha) h

theorem tors_sub {x y : Kb} (hx : IsTorsionPt (C := Kb) (G.cd.ψ lam) x)
    (hy : IsTorsionPt (C := Kb) (G.cd.ψ lam) y) : IsTorsionPt (C := Kb) (G.cd.ψ lam) (x - y) := by
  rw [sub_eq_add_neg]
  exact PointClosureProof.isTorsionPt_add hx (PointClosureProof.isTorsionPt_neg hy)

variable (G lam) in
/-- Independence modulo torsion. -/
def Indep {t : ℕ} (u : Fin t → Kb) : Prop :=
  ∀ b : Fin t → Kb, (∀ l, b l ∈ endDiffs (G.cd.ψ lam)) →
    IsTorsionPt (C := Kb) (G.cd.ψ lam) (∑ l, psiEnd G lam (b l) (u l)) → b = 0

/-! ## A maximal independent family -/

theorem comb_neg {t : ℕ} (u : Fin t → Kb) {c : Fin t → Kb}
    (hc : ∀ l, c l ∈ endDiffs (G.cd.ψ lam)) :
    comb G lam u (fun l => -c l) = -comb G lam u c := by
  unfold comb
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ => BdFinPsi.neg_coef G lam (hc l) _

/-- **A maximal independent family** with a uniform denominator `a_1`. -/
theorem exists_basis (hmax : HasMaxOrders G) (S : Finset Kb) :
    ∃ (t : ℕ) (u : Fin t → Kb), t ≤ S.card ∧ (∀ l, u l ∈ bSpan G lam S) ∧ Indep G lam u ∧
      ∃ a₁ : Polynomial Fq, a₁ ≠ 0 ∧ ∀ z ∈ bSpan G lam S, ∃ β : Fin t → Kb,
        (∀ l, β l ∈ endDiffs (G.cd.ψ lam)) ∧
        IsTorsionPt (C := Kb) (G.cd.ψ lam) (psiAct (G.cd.ψ lam) a₁ z - comb G lam u β) := by
  classical
  set Good : ℕ → Prop := fun n => ∃ u : Fin n → Kb, (∀ l, u l ∈ bSpan G lam S) ∧ Indep G lam u
  have hgood0 : Good 0 := ⟨Fin.elim0, fun l => l.elim0, fun b _ _ => funext fun l => l.elim0⟩
  have hle : ∀ n, Good n → n ≤ S.card := fun n ⟨u, hu, hind⟩ =>
    BdFinPsi.rank_le_card G lam hmax S u hu hind
  set t := Nat.findGreatest Good S.card
  have hgt : Good t := Nat.findGreatest_spec (Nat.zero_le _) hgood0
  have hnot : ¬ Good (t + 1) := fun h =>
    absurd (Nat.le_findGreatest (hle _ h) h) (by omega)
  obtain ⟨u, hu, hind⟩ := hgt
  refine ⟨t, u, hle t ⟨u, hu, hind⟩, hu, hind, ?_⟩
  -- each `s ∈ S` is dependent on `u`
  have hdep : ∀ s : S, ∃ (bs : Fin t → Kb) (cs : Kb), (∀ l, bs l ∈ endDiffs (G.cd.ψ lam)) ∧
      cs ∈ endDiffs (G.cd.ψ lam) ∧ cs ≠ 0 ∧
      IsTorsionPt (C := Kb) (G.cd.ψ lam) (comb G lam u bs + psiEnd G lam cs s) := by
    intro s
    have hsnoc : ¬ Indep G lam (Fin.snoc u (s : Kb) : Fin (t + 1) → Kb) := fun h =>
      hnot ⟨_, fun l => by
        refine Fin.lastCases ?_ (fun i => ?_) l
        · rw [Fin.snoc_last]; exact bSpan_mem s.2
        · rw [Fin.snoc_castSucc]; exact hu i, h⟩
    unfold Indep at hsnoc
    push Not at hsnoc
    obtain ⟨b, hb, htor, hb0⟩ := hsnoc
    rw [Fin.sum_univ_castSucc] at htor
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at htor
    refine ⟨fun l => b (Fin.castSucc l), b (Fin.last t), fun l => hb _, hb _, fun hc0 => ?_, htor⟩
    rw [hc0, BdFinPsi.zero_coef, add_zero] at htor
    have := hind _ (fun l => hb _) htor
    apply hb0
    funext l
    refine Fin.lastCases ?_ (fun i => ?_) l
    · exact hc0
    · exact congrFun this i
  choose bs cs hbs hcs hcs0 htor using hdep
  let g : S → G.E lam := fun s =>
    (⟨cs s, ParamConstr.endDiffs_subset_endField _ (hcs s)⟩ : G.E lam)⁻¹
  obtain ⟨a₁, ha₁, hag⟩ := BdFinPsi.exists_clear_fin G lam hmax g
  refine ⟨a₁, ha₁, ?_⟩
  set ds : S → Kb := fun s => polyToK a₁ * (g s : Kb)
  have hds : ∀ s, ds s ∈ endDiffs (G.cd.ψ lam) := hag
  have hdc : ∀ s, ds s * cs s = polyToK a₁ := fun s => by
    have hne : (⟨cs s, ParamConstr.endDiffs_subset_endField _ (hcs s)⟩ : G.E lam) ≠ 0 :=
      fun h => hcs0 s (congrArg Subtype.val h)
    have : (g s : Kb) * cs s = 1 := by
      have := congrArg Subtype.val (inv_mul_cancel₀ hne)
      simpa [g] using this
    simp only [ds]; rw [mul_assoc, this, mul_one]
  set β : S → Fin t → Kb := fun s l => -(ds s * bs s l)
  have hβ : ∀ s l, β s l ∈ endDiffs (G.cd.ψ lam) := fun s l =>
    Hnorm.endDiffs_neg G lam _ (BdFinPsi.mul_mem G lam (hds s) (hbs s l))
  have hrep : ∀ s : S, IsTorsionPt (C := Kb) (G.cd.ψ lam)
      (psiAct (G.cd.ψ lam) a₁ (s : Kb) - ∑ l, psiEnd G lam (β s l) (u l)) := by
    intro s
    have h1 := BdFinPsi.torsion G lam (hds s) (htor s)
    have e : psiEnd G lam (ds s) (comb G lam u (bs s) + psiEnd G lam (cs s) s) =
        psiAct (G.cd.ψ lam) a₁ (s : Kb) - ∑ l, psiEnd G lam (β s l) (u l) := by
      rw [BdFinPsi.add_pt G lam (hds s), ← BdFinPsi.mul_coef G lam (hds s) (hcs s), hdc s,
        ← BdFinPsi.psiAct_eq, ← comb_mul u (hds s) (hbs s)]
      have : ∑ l, psiEnd G lam (β s l) (u l) = comb G lam u (fun l => -(ds s * bs s l)) := rfl
      rw [this, comb_neg u (fun l => BdFinPsi.mul_mem G lam (hds s) (hbs s l))]
      ring
    rw [← e]; exact h1
  intro z hz
  obtain ⟨c, hc, rfl⟩ := hz
  refine ⟨fun l => ∑ s, c s * β s l, fun l => BdFinPsi.sum_mem_endDiffs G lam _ _
    fun s _ => BdFinPsi.mul_mem G lam (hc s) (hβ s l), ?_⟩
  exact BdFinPsi.subst G lam a₁ u (fun s : S => (s : Kb)) β hβ hrep c hc

/-! ## A lower bound for `ĥ` on `P` -/

theorem evalAdd_mem' (M : IntermediateField (RatFunc Fq) Kb) {b : ℕ → Kb} (N : ℕ)
    (hN : ∀ i, N < i → b i = 0) (hb : ∀ i, b i ∈ M) {z : Kb} (hz : z ∈ M) :
    evalAdd (Fintype.card Fq) b z ∈ M := by
  unfold evalAdd
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (N + 1))]
  · refine M.sum_mem fun i _ => ?_
    simpa using mul_mem (hb i) (pow_mem hz (Fintype.card Fq ^ i))
  · intro i hi
    rw [Function.mem_support] at hi
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra h
    exact hi (by simp [hN i (by omega)])

/-- **Northcott.** `ĥ ≥ δ > 0` on the non-torsion points of `bSpan S`. -/
theorem exists_delta (S : Finset Kb) : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ bSpan G lam S,
    ¬ IsTorsionPt (C := Kb) (G.cd.ψ lam) z → δ ≤ hhatBlock G lam z := by
  classical
  obtain ⟨K, hK, hSK⟩ := Sec9Wiring.exists_goodField G S
  have : FiniteDimensional (RatFunc Fq) K := hK.1
  set T : Set Kb := {z | z ∈ bSpan G lam S ∧ ¬ IsTorsionPt (C := Kb) (G.cd.ψ lam) z}
  have hTK : T ⊆ K := by
    rintro _ ⟨⟨c, hc, rfl⟩, -⟩
    refine K.sum_mem fun s _ => ?_
    obtain ⟨N, hN⟩ := (Sec5PolarProof.endoOf_spec G lam (hc s)).1.2.2.1
    exact evalAdd_mem' K N hN (fun i => hK.2.2 lam _ (Sec5PolarProof.endoOf_spec G lam (hc s)).1 i)
      (hSK s s.2)
  have hcl : ∀ z ∈ T, ∀ a : Polynomial Fq, a ≠ 0 →
      ZilberPink.Infra.FFHeight.phiEval (G.cd.ψ lam) a z ∈ T := by
    rintro z ⟨hz, hnt⟩ a ha
    refine ⟨?_, fun h => hnt (torsion_of_psiAct ha h)⟩
    change psiAct (G.cd.ψ lam) a z ∈ bSpan G lam S
    rw [BdFinPsi.psiAct_eq]
    exact bSpan_psiEnd (BdFinPsi.polyToK_mem G lam a) hz
  obtain ⟨l, hl0, hl⟩ := GammaHt.exists_lower_bound (G.cd.ψ lam) K T hTK hcl (fun z hz => hz.2)
  exact ⟨l, hl0, fun z hz hnt => hl z ⟨hz, hnt⟩⟩

/-! ## Coordinates -/

section Coord

variable {t : ℕ} (u : Fin t → Kb) (S : Finset Kb) (a₁ : Polynomial Fq)

/-- `x ∈ E_λ^t` is the coordinate vector of `z ∈ bSpan S`: `ψ_{a_1} z ≡ ∑_l ψ_{a_1 x_l}(u_l)`. -/
def IsCoord (z : Kb) (x : Fin t → G.E lam) : Prop :=
  z ∈ bSpan G lam S ∧ (∀ l, polyToK a₁ * (x l : Kb) ∈ endDiffs (G.cd.ψ lam)) ∧
    IsTorsionPt (C := Kb) (G.cd.ψ lam)
      (psiAct (G.cd.ψ lam) a₁ z - comb G lam u fun l => polyToK a₁ * (x l : Kb))

variable {u S a₁}

theorem psiAct_add (a : Polynomial Fq) (z z' : Kb) :
    psiAct (G.cd.ψ lam) a (z + z') = psiAct (G.cd.ψ lam) a z + psiAct (G.cd.ψ lam) a z' := by
  rw [BdFinPsi.psiAct_eq, BdFinPsi.psiAct_eq, BdFinPsi.psiAct_eq,
    BdFinPsi.add_pt G lam (BdFinPsi.polyToK_mem G lam a)]

theorem coord_add {z z' : Kb} {x x' : Fin t → G.E lam} (h : IsCoord (G := G) (lam := lam) u S a₁ z x)
    (h' : IsCoord u S a₁ z' x') : IsCoord u S a₁ (z + z') (x + x') := by
  refine ⟨bSpan_add h.1 h'.1, fun l => ?_, ?_⟩
  · have := TwoIneqB.add_mem_endDiffs G lam (h.2.1 l) (h'.2.1 l)
    simpa [mul_add] using this
  · have e : (fun l => polyToK a₁ * (((x + x') l : G.E lam) : Kb)) =
        fun l => polyToK a₁ * (x l : Kb) + polyToK a₁ * (x' l : Kb) := by
      funext l; simp [mul_add]
    rw [e, comb_add u h.2.1 h'.2.1, psiAct_add]
    have := PointClosureProof.isTorsionPt_add h.2.2 h'.2.2
    convert this using 1; ring

theorem coord_smul {e : G.E lam} (he : (e : Kb) ∈ endDiffs (G.cd.ψ lam)) {z : Kb}
    {x : Fin t → G.E lam} (h : IsCoord (G := G) (lam := lam) u S a₁ z x) :
    IsCoord u S a₁ (psiEnd G lam e z) (e • x) := by
  refine ⟨bSpan_psiEnd he h.1, fun l => ?_, ?_⟩
  · have := BdFinPsi.mul_mem G lam he (h.2.1 l)
    convert this using 1
    simp only [Pi.smul_apply, smul_eq_mul, IntermediateField.coe_mul]; ring
  · have e1 : (fun l => polyToK a₁ * (((e • x) l : G.E lam) : Kb)) =
        fun l => (e : Kb) * (polyToK a₁ * (x l : Kb)) := by
      funext l; simp only [Pi.smul_apply, smul_eq_mul, IntermediateField.coe_mul]; ring
    rw [e1, comb_mul u he h.2.1, ← BdFinPsi.psiAct_comm G lam he, ← BdFinPsi.sub_pt G lam he]
    exact BdFinPsi.torsion G lam he h.2.2

theorem coord_zero : IsCoord (G := G) (lam := lam) u S a₁ 0 0 := by
  refine ⟨bSpan_zero S, fun l => by simpa using zero_mem' (G := G) (lam := lam), ?_⟩
  have e : (fun l => polyToK a₁ * (((0 : Fin t → G.E lam) l : G.E lam) : Kb)) = fun _ => 0 := by
    funext l; simp
  rw [e, comb_zero, BdFinPsi.psiAct_eq, BdFinPsi.zero_pt, sub_zero]
  exact PointClosureProof.isTorsionPt_zero

theorem neg_one_mem : (-1 : Kb) ∈ endDiffs (G.cd.ψ lam) := Hnorm.endDiffs_neg G lam _ one_mem'

theorem coord_neg {z : Kb} {x : Fin t → G.E lam} (h : IsCoord (G := G) (lam := lam) u S a₁ z x) :
    IsCoord u S a₁ (-z) (-x) := by
  have h1 := coord_smul (e := -1) (by simpa using neg_one_mem (G := G) (lam := lam)) h
  have e1 : psiEnd G lam ((-1 : G.E lam) : Kb) z = -z := by
    rw [show ((-1 : G.E lam) : Kb) = -1 by simp, BdFinPsi.neg_coef G lam one_mem',
      BdFinPsi.one_coef]
  rw [e1, neg_one_smul] at h1
  exact h1

theorem coord_sub {z z' : Kb} {x x' : Fin t → G.E lam} (h : IsCoord (G := G) (lam := lam) u S a₁ z x)
    (h' : IsCoord u S a₁ z' x') : IsCoord u S a₁ (z - z') (x - x') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact coord_add h (coord_neg h')

theorem coord_basis (hu : ∀ l, u l ∈ bSpan G lam S) (l : Fin t) :
    IsCoord (G := G) (lam := lam) u S a₁ (u l) (Pi.single l 1) := by
  classical
  refine ⟨hu l, fun k => ?_, ?_⟩
  · by_cases h : k = l
    · subst h; simpa using BdFinPsi.polyToK_mem G lam a₁
    · simpa [Pi.single_apply, h] using zero_mem' (G := G) (lam := lam)
  · have : (comb G lam u fun k => polyToK a₁ * (((Pi.single l 1 : Fin t → G.E lam) k : G.E lam) : Kb))
        = psiAct (G.cd.ψ lam) a₁ (u l) := by
      unfold comb
      rw [Finset.sum_eq_single l, BdFinPsi.psiAct_eq]
      · simp
      · intro k _ hk; simp [hk, BdFinPsi.zero_coef]
      · simp
    rw [this, sub_self]; exact PointClosureProof.isTorsionPt_zero

theorem coord_comb (hu : ∀ l, u l ∈ bSpan G lam S) (g : Fin t → G.E lam)
    (hg : ∀ l, (g l : Kb) ∈ endDiffs (G.cd.ψ lam)) :
    IsCoord (G := G) (lam := lam) u S a₁ (comb G lam u fun l => (g l : Kb)) g := by
  classical
  have key : ∀ s : Finset (Fin t), IsCoord (G := G) (lam := lam) u S a₁
      (∑ l ∈ s, psiEnd G lam (g l) (u l)) (∑ l ∈ s, g l • (Pi.single l 1 : Fin t → G.E lam)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using coord_zero
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact coord_add (coord_smul (hg a) (coord_basis hu a)) ih
  have hx : (∑ l, g l • (Pi.single l 1 : Fin t → G.E lam)) = g := by
    funext k; simp [Finset.sum_apply, Pi.single_apply]
  have := key Finset.univ
  rw [hx] at this
  exact this

theorem coord_tors (hind : Indep G lam u) (ha₁ : a₁ ≠ 0) {z : Kb} {x : Fin t → G.E lam}
    (h : IsCoord (G := G) (lam := lam) u S a₁ z x) (hz : IsTorsionPt (C := Kb) (G.cd.ψ lam) z) :
    x = 0 := by
  have h1 : IsTorsionPt (C := Kb) (G.cd.ψ lam) (psiAct (G.cd.ψ lam) a₁ z) := by
    rw [BdFinPsi.psiAct_eq]; exact BdFinPsi.torsion G lam (BdFinPsi.polyToK_mem G lam a₁) hz
  have h2 := tors_sub h1 h.2.2
  rw [sub_sub_cancel] at h2
  have h3 := hind _ h.2.1 h2
  funext l
  have := congrFun h3 l
  simp only [Pi.zero_apply, mul_eq_zero] at this
  rcases this with h0 | h0
  · exact absurd h0 (Sec5.ThetaAlg.polyToK_ne_zero ha₁)
  · exact Subtype.ext h0

theorem coord_zero_tors (ha₁ : a₁ ≠ 0) {z : Kb} (h : IsCoord (G := G) (lam := lam) u S a₁ z 0) :
    IsTorsionPt (C := Kb) (G.cd.ψ lam) z := by
  have e : (fun l => polyToK a₁ * (((0 : Fin t → G.E lam) l : G.E lam) : Kb)) = fun _ => 0 := by
    funext l; simp
  have h2 := h.2.2
  rw [e, comb_zero, sub_zero] at h2
  exact torsion_of_psiAct ha₁ h2

theorem coord_unique (hind : Indep G lam u) (ha₁ : a₁ ≠ 0) {z : Kb} {x x' : Fin t → G.E lam}
    (h : IsCoord (G := G) (lam := lam) u S a₁ z x) (h' : IsCoord u S a₁ z x') : x = x' := by
  have := coord_tors hind ha₁ (coord_sub h h') (by rw [sub_self]; exact PointClosureProof.isTorsionPt_zero)
  exact sub_eq_zero.mp this

theorem Hgt_coord (hmax : HasMaxOrders G) (ha₁ : a₁ ≠ 0) {z : Kb} {x : Fin t → G.E lam}
    (h : IsCoord (G := G) (lam := lam) u S a₁ z x) : Hgt G lam u x = hhatBlock G lam z := by
  rw [Hgt_eq u hmax x a₁ ⟨ha₁, h.2.1⟩]
  set c := comb G lam u fun l => polyToK a₁ * (x l : Kb)
  have e : c = psiAct (G.cd.ψ lam) a₁ z + -(psiAct (G.cd.ψ lam) a₁ z - c) := by ring
  rw [e, hhatBlock, ZilberPinkLowDim.canHeight_add_torsion _ _
    (PointClosureProof.isTorsionPt_neg h.2.2)]
  rw [← hhatBlock, hhat_psiAct a₁ ha₁, mul_div_cancel_left₀ _ (absApow_pos a₁).ne']

theorem coord_exists (ha₁ : a₁ ≠ 0)
    (hrep : ∀ z ∈ bSpan G lam S, ∃ β : Fin t → Kb, (∀ l, β l ∈ endDiffs (G.cd.ψ lam)) ∧
      IsTorsionPt (C := Kb) (G.cd.ψ lam) (psiAct (G.cd.ψ lam) a₁ z - comb G lam u β))
    {z : Kb} (hz : z ∈ bSpan G lam S) : ∃ x : Fin t → G.E lam, IsCoord u S a₁ z x := by
  obtain ⟨β, hβ, htor⟩ := hrep z hz
  set x : Fin t → G.E lam := fun l =>
    (⟨β l, ParamConstr.endDiffs_subset_endField _ (hβ l)⟩ : G.E lam) *
      (Sec5PosCurves.polyE G lam a₁)⁻¹
  have hx : ∀ l, polyToK a₁ * (x l : Kb) = β l := fun l => by
    have h0 : (polyToK a₁ : Kb) ≠ 0 := Sec5.ThetaAlg.polyToK_ne_zero ha₁
    simp only [x, IntermediateField.coe_mul, IntermediateField.coe_inv]
    rw [show ((Sec5PosCurves.polyE G lam a₁ : G.E lam) : Kb) = polyToK a₁ from rfl]
    field_simp
  refine ⟨x, ⟨hz, fun l => by rw [hx l]; exact hβ l, ?_⟩⟩
  have : (fun l => polyToK a₁ * (x l : Kb)) = β := funext hx
  rw [this]; exact htor

end Coord

/-! ## The lattice in the coordinates of a basis of maximal determinant -/

section Lat

variable {t : ℕ} (u : Fin t → Kb) (S : Finset Kb) (a₁ : Polynomial Fq) (v : Fin t → Fin t → G.E lam)

theorem coeVec_zero : coeVec G lam (0 : Fin t → G.E lam) = 0 := by
  funext l; exact ReducedLattice.coeE_zero G lam

theorem coeVec_neg (x : Fin t → G.E lam) : coeVec G lam (-x) = -coeVec G lam x := by
  funext l; exact map_neg (Sec5.coeEHom G lam) (x l)

/-- The image of `bSpan S` in the coordinates `V⁻¹` of the basis `v`. -/
def latL : AddSubgroup (Fin t → Einf G lam) where
  carrier := {w | ∃ z x, IsCoord (G := G) (lam := lam) u S a₁ z x ∧
    w = coeVec G lam ((colMat v)⁻¹ *ᵥ x)}
  add_mem' := by
    rintro _ _ ⟨z, x, h, rfl⟩ ⟨z', x', h', rfl⟩
    exact ⟨z + z', x + x', coord_add h h', by rw [Matrix.mulVec_add, coeVec_add]⟩
  zero_mem' := ⟨0, 0, coord_zero, by rw [Matrix.mulVec_zero, coeVec_zero]⟩
  neg_mem' := by
    rintro _ ⟨z, x, h, rfl⟩
    exact ⟨-z, -x, coord_neg h, by rw [Matrix.mulVec_neg, coeVec_neg]⟩

variable {u S a₁ v}

theorem coord_sum {ι : Type*} (s : Finset ι) (b : ι → G.E lam)
    (hb : ∀ i, (b i : Kb) ∈ endDiffs (G.cd.ψ lam)) (z : ι → Kb) (x : ι → Fin t → G.E lam)
    (h : ∀ i, IsCoord (G := G) (lam := lam) u S a₁ (z i) (x i)) :
    IsCoord (G := G) (lam := lam) u S a₁ (∑ i ∈ s, psiEnd G lam (b i) (z i))
      (∑ i ∈ s, b i • x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coord_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact coord_add (coord_smul (hb a) (h a)) ih

theorem coeVec_mulVec_sum {ι : Type*} (s : Finset ι) (b : ι → G.E lam) (x : ι → Fin t → G.E lam) :
    coeVec G lam ((colMat v)⁻¹ *ᵥ ∑ i ∈ s, b i • x i) =
      ∑ i ∈ s, coeE G (b i) • coeVec G lam ((colMat v)⁻¹ *ᵥ x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.mulVec_zero, coeVec_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.mulVec_add, coeVec_add, ih,
      Matrix.mulVec_smul, coeVec_smul]

theorem mulVec_inj (hvdet : (colMat v).det ≠ 0) {x y : Fin t → G.E lam}
    (h : coeVec G lam ((colMat v)⁻¹ *ᵥ x) = coeVec G lam ((colMat v)⁻¹ *ᵥ y)) : x = y := by
  have h1 := congrArg (fun w => colMat v *ᵥ w) (coeVec_injective h)
  simp only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hvdet),
    Matrix.one_mulVec] at h1
  exact h1

theorem latL_isLat (hmax : HasMaxOrders G) (hind : Indep G lam u) (ha₁ : a₁ ≠ 0)
    (hu : ∀ l, u l ∈ bSpan G lam S) {δ : ℝ} (hδ : 0 < δ)
    (hδz : ∀ z ∈ bSpan G lam S, ¬ IsTorsionPt (C := Kb) (G.cd.ψ lam) z → δ ≤ hhatBlock G lam z)
    (hvdet : (colMat v).det ≠ 0) (hvU : ∀ l, InU u (v l)) :
    (∀ c ∈ intE G lam, ∀ w ∈ latL u S a₁ v, coeE G c • w ∈ latL u S a₁ v) ∧
    (∃ r : ℝ, 0 < r ∧ ∀ w ∈ latL u S a₁ v, w ≠ 0 → r ≤ ‖w‖) ∧
    (∃ R : ℝ, ∀ y : Fin t → Einf G lam, ∃ w ∈ latL u S a₁ v, ‖y - w‖ ≤ R) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rintro c hc _ ⟨z, x, h, rfl⟩
    exact ⟨_, c • x, coord_smul (hmax lam _ c.2 hc) h, by rw [Matrix.mulVec_smul, coeVec_smul]⟩
  · refine ⟨min 1 (δ / (t + 1)), lt_min one_pos (by positivity), ?_⟩
    rintro _ ⟨z, x, h, rfl⟩ hw0
    have hx0 : x ≠ 0 := by rintro rfl; apply hw0; rw [Matrix.mulVec_zero, coeVec_zero]
    have hnt : ¬ IsTorsionPt (C := Kb) (G.cd.ψ lam) z := fun ht => hx0 (coord_tors hind ha₁ h ht)
    have h1 := hδz z h.1 hnt
    rw [← Hgt_coord hmax ha₁ h] at h1
    have h2 := Hgt_le_pnorm (u := u) hmax hvdet hvU x
    by_contra hlt
    push Not at hlt
    have hp : pnorm v x < min 1 (δ / (t + 1)) := hlt
    have hp1 : pnorm v x ≤ 1 := hp.le.trans (min_le_left _ _)
    have hp2 : pnorm v x < δ / (t + 1) := hp.trans_le (min_le_right _ _)
    have h3 : pnorm v x ^ (G.cd.ψ lam).r ≤ pnorm v x ^ 1 :=
      pow_le_pow_of_le_one (pnorm_nonneg x) hp1 (G.cd.ψ lam).r_pos
    rw [pow_one] at h3
    have h4 : (t : ℝ) * pnorm v x ^ (G.cd.ψ lam).r ≤ t * (δ / (t + 1)) :=
      mul_le_mul_of_nonneg_left (h3.trans hp2.le) (by positivity)
    have h5 : (t : ℝ) * (δ / (t + 1)) < δ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  · obtain ⟨R0, hR0⟩ := latB_cocpt (G := G) (lam := lam) (t := t)
    set Minf := (Sec5.coeEHom G lam).mapMatrix (colMat v)⁻¹
    set Vinf := (Sec5.coeEHom G lam).mapMatrix (colMat v)
    have hMV : Minf * Vinf = 1 := by
      rw [← map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hvdet), map_one]
    have hcoe : ∀ x : Fin t → G.E lam,
        coeVec G lam ((colMat v)⁻¹ *ᵥ x) = Minf *ᵥ coeVec G lam x := fun x => by
      funext i; exact RingHom.map_mulVec (Sec5.coeEHom G lam) _ x i
    set Cm := ∑ i, ∑ j, ‖Minf i j‖
    have hbound : ∀ d : Fin t → Einf G lam, ‖Minf *ᵥ d‖ ≤ Cm * ‖d‖ := by
      intro d
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
      calc ‖(Minf *ᵥ d) i‖ = ‖∑ j, Minf i j * d j‖ := rfl
        _ ≤ ∑ j, ‖Minf i j‖ * ‖d‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm d j) (norm_nonneg _))
        _ = (∑ j, ‖Minf i j‖) * ‖d‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ Cm * ‖d‖ := mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (f := fun i => ∑ j, ‖Minf i j‖)
              (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ i))
            (norm_nonneg _)
    refine ⟨Cm * R0, fun y => ?_⟩
    obtain ⟨_, ⟨g, hg, rfl⟩, hgd⟩ := hR0 (Vinf *ᵥ y)
    have hgE : ∀ l, (g l : Kb) ∈ endDiffs (G.cd.ψ lam) := fun l => hmax lam _ (g l).2 (hg l)
    refine ⟨_, ⟨_, g, coord_comb hu g hgE, rfl⟩, ?_⟩
    have : y - coeVec G lam ((colMat v)⁻¹ *ᵥ g) = Minf *ᵥ (Vinf *ᵥ y - coeVec G lam g) := by
      rw [hcoe, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hMV, Matrix.one_mulVec]
    rw [this]
    exact (hbound _).trans (mul_le_mul_of_nonneg_left hgd (by positivity))

end Lat

end

end ZilberPinkCurves.ReducedCor
