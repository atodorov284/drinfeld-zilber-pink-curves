module

public import DrinfeldZilberPinkCurves.Infra.ReducedLattice
public import DrinfeldZilberPinkCurves.Infra.BdFinPsi
public import DrinfeldZilberPinkCurves.Infra.GammaDir
public import DrinfeldZilberPinkCurves.Infra.GammaHt

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# The height `ĥ` on `P ⊗ E_λ` in coordinates (`cor:reduced`)

Fix `u_1, …, u_t ∈ ψ_λ(k̄)`. For `x ∈ E_λ^t` put `Hgt x = ĥ(∑_l ψ_{a x_l}(u_l)) / |a|^r` for a clearing
denominator `a ∈ A ∖ 0` (`a x ∈ B^t`), independent of `a`. It is subadditive, `Hgt (e x) ≤ |e|^r Hgt x`
for `e ∈ E_λ`, and `Hgt x ≤ |x|^r ∑_l ĥ(u_l)`. If the `u_l` are independent modulo torsion and `Hgt`
is bounded below on `B^t ∖ 0`, then `Hgt x ≥ κ |x|^r` (positive definiteness, from compactness of the
unit sphere of `E_{λ,∞}^t` and `lem:dirichlet`, as in the manuscript's proof of `cor:reduced`).
-/

universe v w

namespace ZilberPinkCurves.ReducedHt

open DenisAxSchanuel WeakZilberPink ZilberPinkLowDim ZilberPinkLowDim.Sec5 Filter
open scoped Topology

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb) (lam : Fin G.cd.ℓ) {t : ℕ} (u : Fin t → Kb)

/-- `∑_l ψ_{c_l}(u_l)`. -/
def comb (c : Fin t → Kb) : Kb := ∑ l, psiEnd G lam (c l) (u l)

/-- `a` clears `x`: `a ≠ 0` and `a x ∈ B^t`. -/
def IsClr (x : Fin t → G.E lam) (a : Polynomial Fq) : Prop :=
  a ≠ 0 ∧ ∀ l, polyToK a * (x l : Kb) ∈ endDiffs (G.cd.ψ lam)

/-- A chosen clearing denominator. -/
def clr (x : Fin t → G.E lam) : Polynomial Fq := Classical.epsilon (IsClr G lam x)

/-- `Hgt x = ĥ(∑_l ψ_{a x_l}(u_l)) / |a|^r`. -/
def Hgt (x : Fin t → G.E lam) : ℝ :=
  hhatBlock G lam (comb G lam u fun l => polyToK (clr G lam x) * (x l : Kb)) /
    absApow G lam (clr G lam x)

/-- Coordinates in `E_{λ,∞}`. -/
def coeVec (x : Fin t → G.E lam) : Fin t → Einf G lam := fun l => coeE G (x l)

variable {G lam}

theorem clr_spec (hmax : HasMaxOrders G) (x : Fin t → G.E lam) : IsClr G lam x (clr G lam x) :=
  Classical.epsilon_spec (BdFinPsi.exists_clear_fin G lam hmax x)

theorem comb_add {c c' : Fin t → Kb} (hc : ∀ l, c l ∈ endDiffs (G.cd.ψ lam))
    (hc' : ∀ l, c' l ∈ endDiffs (G.cd.ψ lam)) :
    comb G lam u (fun l => c l + c' l) = comb G lam u c + comb G lam u c' := by
  unfold comb
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => BdFinPsi.add_coef G lam (hc l) (hc' l) _

theorem comb_mul {e : Kb} (he : e ∈ endDiffs (G.cd.ψ lam)) {c : Fin t → Kb}
    (hc : ∀ l, c l ∈ endDiffs (G.cd.ψ lam)) :
    comb G lam u (fun l => e * c l) = psiEnd G lam e (comb G lam u c) := by
  unfold comb
  rw [BdFinPsi.sum_pt G lam he]
  exact Finset.sum_congr rfl fun l _ => BdFinPsi.mul_coef G lam he (hc l) _

theorem comb_zero : comb G lam u (fun _ => 0) = 0 := by
  unfold comb; simp [BdFinPsi.zero_coef]

theorem psiAct_eq_phiEval (a : Polynomial Fq) (z : Kb) :
    psiAct (G.cd.ψ lam) a z = ZilberPink.Infra.FFHeight.phiEval (G.cd.ψ lam) a z := rfl

theorem canHeight_psiEnd_le {c : Kb} (hc : c ∈ endDiffs (G.cd.ψ lam)) (z : Kb) :
    hhatBlock G lam (psiEnd G lam c z) ≤ absE (G.E lam) c ^ (G.cd.ψ lam).r * hhatBlock G lam z := by
  have h := Sec5.canHeight_evalAdd_endo_le G lam
    (Sec5PolarProof.endoOf_spec G lam hc).1 z
  rw [(Sec5PolarProof.endoOf_spec G lam hc).2] at h
  exact h

theorem hhat_psiAct (a : Polynomial Fq) (ha : a ≠ 0) (z : Kb) :
    hhatBlock G lam (psiAct (G.cd.ψ lam) a z) = absApow G lam a * hhatBlock G lam z :=
  ZilberPink.Infra.FFHeight.canHeight_phi (G.cd.ψ lam) ha z

theorem absApow_pos (a : Polynomial Fq) : 0 < absApow G lam a := by
  unfold absApow
  have : (0 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.card_pos
  positivity

theorem absApow_mul {a a' : Polynomial Fq} (ha : a ≠ 0) (ha' : a' ≠ 0) :
    absApow G lam (a * a') = absApow G lam a * absApow G lam a' := by
  unfold absApow
  rw [Polynomial.natDegree_mul ha ha', mul_add, pow_add]

/-- Independence of the clearing denominator. -/
theorem Hgt_eq (hmax : HasMaxOrders G) (x : Fin t → G.E lam) (a : Polynomial Fq)
    (ha : IsClr G lam x a) :
    Hgt G lam u x = hhatBlock G lam (comb G lam u fun l => polyToK a * (x l : Kb)) /
      absApow G lam a := by
  obtain ⟨h0, h0c⟩ := clr_spec hmax x
  set a0 := clr G lam x
  unfold Hgt
  rw [div_eq_div_iff (absApow_pos a0).ne' (absApow_pos a).ne']
  have e1 : comb G lam u (fun l => polyToK a * (polyToK a0 * (x l : Kb))) =
      psiAct (G.cd.ψ lam) a (comb G lam u fun l => polyToK a0 * (x l : Kb)) := by
    rw [BdFinPsi.psiAct_eq, comb_mul u (BdFinPsi.polyToK_mem G lam a) h0c]
  have e2 : comb G lam u (fun l => polyToK a0 * (polyToK a * (x l : Kb))) =
      psiAct (G.cd.ψ lam) a0 (comb G lam u fun l => polyToK a * (x l : Kb)) := by
    rw [BdFinPsi.psiAct_eq, comb_mul u (BdFinPsi.polyToK_mem G lam a0) ha.2]
  have e3 : comb G lam u (fun l => polyToK a * (polyToK a0 * (x l : Kb))) =
      comb G lam u (fun l => polyToK a0 * (polyToK a * (x l : Kb))) := by
    congr 1; funext l; ring
  have h1 := hhat_psiAct (G := G) (lam := lam) a ha.1
    (comb G lam u fun l => polyToK a0 * (x l : Kb))
  have h2 := hhat_psiAct (G := G) (lam := lam) a0 h0
    (comb G lam u fun l => polyToK a * (x l : Kb))
  rw [← e1, e3, e2, h2] at h1
  linarith

theorem Hgt_nonneg (x : Fin t → G.E lam) : 0 ≤ Hgt G lam u x :=
  div_nonneg (ZilberPink.Infra.FFHeight.canHeight_nonneg _ _) (absApow_pos _).le

theorem isClr_one {x : Fin t → G.E lam} (hx : ∀ l, (x l : Kb) ∈ endDiffs (G.cd.ψ lam)) :
    IsClr G lam x 1 := ⟨one_ne_zero, fun l => by rw [map_one, one_mul]; exact hx l⟩

/-- On `B^t`, `Hgt x = ĥ(∑_l ψ_{x_l}(u_l))`. -/
theorem Hgt_int (hmax : HasMaxOrders G) {x : Fin t → G.E lam}
    (hx : ∀ l, (x l : Kb) ∈ endDiffs (G.cd.ψ lam)) :
    Hgt G lam u x = hhatBlock G lam (comb G lam u fun l => (x l : Kb)) := by
  rw [Hgt_eq u hmax x 1 (isClr_one hx)]
  simp [absApow]

theorem Hgt_zero (hmax : HasMaxOrders G) : Hgt G lam u (0 : Fin t → G.E lam) = 0 := by
  rw [Hgt_int u hmax (fun l => by simpa using Sec5PosN1.zero_mem_endDiffs' G lam)]
  have : (fun l => ((0 : Fin t → G.E lam) l : Kb)) = fun _ => 0 := by funext l; simp
  rw [this, comb_zero]
  exact ZilberPink.Infra.FFHeight.canHeight_zero _

/-- A common clearing denominator of two vectors. -/
theorem exists_clr₂ (hmax : HasMaxOrders G) (x y : Fin t → G.E lam) :
    ∃ a : Polynomial Fq, IsClr G lam x a ∧ IsClr G lam y a := by
  obtain ⟨a, ha, hag⟩ := BdFinPsi.exists_clear_fin G lam hmax
    (fun i : Fin t ⊕ Fin t => Sum.elim x y i)
  exact ⟨a, ⟨ha, fun l => hag (Sum.inl l)⟩, ⟨ha, fun l => hag (Sum.inr l)⟩⟩

/-- **Subadditivity.** -/
theorem Hgt_add_le (hmax : HasMaxOrders G) (x y : Fin t → G.E lam) :
    Hgt G lam u (x + y) ≤ Hgt G lam u x + Hgt G lam u y := by
  obtain ⟨a, hx, hy⟩ := exists_clr₂ hmax x y
  have hxy : IsClr G lam (x + y) a := ⟨hx.1, fun l => by
    have := TwoIneqB.add_mem_endDiffs G lam (hx.2 l) (hy.2 l)
    simpa [mul_add] using this⟩
  rw [Hgt_eq u hmax _ a hxy, Hgt_eq u hmax _ a hx, Hgt_eq u hmax _ a hy, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (absApow_pos a).le
  have e : (fun l => polyToK a * (((x + y) l : G.E lam) : Kb)) =
      fun l => polyToK a * (x l : Kb) + polyToK a * (y l : Kb) := by
    funext l; simp [mul_add]
  rw [e, comb_add u hx.2 hy.2]
  exact ZilberPink.Infra.FFHeight.canHeight_add_le _ _ _

theorem Hgt_sum_le (hmax : HasMaxOrders G) {ι : Type*} (s : Finset ι)
    (x : ι → Fin t → G.E lam) : Hgt G lam u (∑ i ∈ s, x i) ≤ ∑ i ∈ s, Hgt G lam u (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Hgt_zero u hmax]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Hgt_add_le u hmax _ _).trans (add_le_add le_rfl ih)

/-- **Homogeneity.** `Hgt (e x) ≤ |e|^r Hgt x`. -/
theorem Hgt_smul_le (hmax : HasMaxOrders G) (e : G.E lam) (x : Fin t → G.E lam) :
    Hgt G lam u (e • x) ≤ absEAbv G lam e ^ (G.cd.ψ lam).r * Hgt G lam u x := by
  obtain ⟨a, ha, hae⟩ := Sec5.ThetaAlg.exists_clear G hmax e
  obtain ⟨a', hx⟩ : ∃ a', IsClr G lam x a' := ⟨_, clr_spec hmax x⟩
  have hex : IsClr G lam (e • x) (a * a') := ⟨mul_ne_zero ha hx.1, fun l => by
    have := DeltaLmul.endDiffs_mul G lam hae (hx.2 l)
    convert this.1 using 1
    simp only [Pi.smul_apply, smul_eq_mul, IntermediateField.coe_mul, map_mul]; ring⟩
  rw [Hgt_eq u hmax _ _ hex, Hgt_eq u hmax _ _ hx]
  have e1 : (comb G lam u fun l => polyToK (a * a') * (((e • x) l : G.E lam) : Kb)) =
      psiEnd G lam (polyToK a * (e : Kb)) (comb G lam u fun l => polyToK a' * (x l : Kb)) := by
    rw [← comb_mul u hae hx.2]
    congr 1; funext l
    simp only [Pi.smul_apply, smul_eq_mul, IntermediateField.coe_mul, map_mul]; ring
  rw [e1, absApow_mul ha hx.1]
  have h1 := canHeight_psiEnd_le hae (comb G lam u fun l => polyToK a' * (x l : Kb))
  have h2 := Sec5.absE_polyToK_mul G lam ha e
  rw [h2, mul_pow] at h1
  have hpa : absApow G lam a = ((Fintype.card Fq : ℝ) ^ a.natDegree) ^ (G.cd.ψ lam).r := by
    unfold absApow; rw [← pow_mul, mul_comm]
  rw [div_le_iff₀ (mul_pos (absApow_pos a) (absApow_pos a')), hpa]
  have hpa' := absApow_pos (G := G) (lam := lam) a'
  have hh0 := ZilberPink.Infra.FFHeight.canHeight_nonneg (G.cd.ψ lam)
    (comb G lam u fun l => polyToK a' * (x l : Kb))
  calc hhatBlock G lam _ ≤ _ := h1
    _ = absEAbv G lam e ^ (G.cd.ψ lam).r *
          (hhatBlock G lam (comb G lam u fun l => polyToK a' * (x l : Kb)) / absApow G lam a') *
          (((Fintype.card Fq : ℝ) ^ a.natDegree) ^ (G.cd.ψ lam).r * absApow G lam a') := by
      field_simp

theorem norm_coeVec_ge (x : Fin t → G.E lam) (l : Fin t) :
    absEAbv G lam (x l) ≤ ‖coeVec G lam x‖ := by
  have := norm_le_pi_norm (coeVec G lam x) l
  rw [show coeVec G lam x l = coeE G (x l) from rfl, Sec5.norm_coeE] at this
  exact this

/-- `Hgt x ≤ |x|^r ∑_l ĥ(u_l)`. -/
theorem Hgt_le_norm (hmax : HasMaxOrders G) (x : Fin t → G.E lam) :
    Hgt G lam u x ≤ ‖coeVec G lam x‖ ^ (G.cd.ψ lam).r * ∑ l, hhatBlock G lam (u l) := by
  classical
  have hx : x = ∑ l, x l • (Pi.single l 1 : Fin t → G.E lam) := by
    funext k; simp [Finset.sum_apply, Pi.single_apply]
  have hs : ∀ l, Hgt G lam u (Pi.single l 1 : Fin t → G.E lam) = hhatBlock G lam (u l) := by
    intro l
    have hint : ∀ k, (((Pi.single l 1 : Fin t → G.E lam) k : G.E lam) : Kb) ∈
        endDiffs (G.cd.ψ lam) := fun k => by
      by_cases h : k = l
      · subst h; simpa using BdFinPsi.polyToK_mem G lam 1
      · simpa [Pi.single_apply, h] using Sec5PosN1.zero_mem_endDiffs' G lam
    rw [Hgt_int u hmax hint]
    unfold comb
    rw [Finset.sum_eq_single l]
    · simp [BdFinPsi.one_coef]
    · intro k _ hk; simp [hk, BdFinPsi.zero_coef]
    · simp
  conv_lhs => rw [hx]
  refine (Hgt_sum_le u hmax _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => (Hgt_smul_le u hmax _ _).trans ?_
  rw [hs l]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) (norm_coeVec_ge x l) _)
    (ZilberPink.Infra.FFHeight.canHeight_nonneg _ _)

/-! ## Positive definiteness -/

theorem coeVec_add (x y : Fin t → G.E lam) : coeVec G lam (x + y) = coeVec G lam x + coeVec G lam y := by
  funext l; exact ReducedLattice.coeE_add G lam _ _

theorem coeVec_sub (x y : Fin t → G.E lam) : coeVec G lam (x - y) = coeVec G lam x - coeVec G lam y := by
  funext l; exact ReducedLattice.coeE_sub G lam _ _

theorem coeVec_smul (e : G.E lam) (x : Fin t → G.E lam) :
    coeVec G lam (e • x) = coeE G e • coeVec G lam x := by
  funext l; exact ReducedLattice.coeE_mul G lam _ _

theorem norm_coeE_eq (e : G.E lam) : ‖coeE G e‖ = absEAbv G lam e := Sec5.norm_coeE G e

theorem coeE_eq_zero {e : G.E lam} (h : coeE G e = 0) : e = 0 := by
  have := norm_coeE_eq (G := G) (lam := lam) e
  rw [h, norm_zero] at this
  exact (AbsoluteValue.eq_zero _).mp this.symm

theorem coeVec_eq_zero {x : Fin t → G.E lam} (h : coeVec G lam x = 0) : x = 0 := by
  funext l; exact coeE_eq_zero (congrFun h l)

theorem coeVec_injective : Function.Injective (coeVec G lam (t := t)) := fun x y h => by
  have := coeVec_eq_zero (G := G) (lam := lam) (x := x - y) (by rw [coeVec_sub, h, sub_self])
  exact sub_eq_zero.mp this

/-- Normalization: a nonzero `x` has a multiple of norm `1` with smaller height ratio. -/
theorem exists_normalize (hmax : HasMaxOrders G) (x : Fin t → G.E lam) (hx : x ≠ 0) :
    ∃ e : G.E lam, ‖coeVec G lam (e • x)‖ = 1 ∧
      Hgt G lam u (e • x) * ‖coeVec G lam x‖ ^ (G.cd.ψ lam).r ≤ Hgt G lam u x := by
  have hcx : coeVec G lam x ≠ 0 := fun h => hx (coeVec_eq_zero h)
  obtain ⟨l, hl⟩ := ReducedLattice.exists_max_coord G lam (coeVec G lam x) hcx
  have hle : ‖coeVec G lam x l‖ ≤ ‖coeVec G lam x‖ := norm_le_pi_norm _ _
  have heq : absEAbv G lam (x l) = ‖coeVec G lam x‖ := by
    rw [← norm_coeE_eq]; exact le_antisymm hle hl
  have hpos : 0 < ‖coeVec G lam x‖ := norm_pos_iff.mpr hcx
  have hxl : x l ≠ 0 := by
    intro h; rw [h, AbsoluteValue.map_zero] at heq; linarith
  refine ⟨(x l)⁻¹, ?_, ?_⟩
  · rw [coeVec_smul, norm_smul, norm_coeE_eq, map_inv₀, heq, inv_mul_cancel₀ hpos.ne']
  · have h := Hgt_smul_le u hmax (x l)⁻¹ x
    rw [map_inv₀, heq, inv_pow] at h
    have hp : 0 < ‖coeVec G lam x‖ ^ (G.cd.ψ lam).r := pow_pos hpos _
    calc Hgt G lam u ((x l)⁻¹ • x) * ‖coeVec G lam x‖ ^ (G.cd.ψ lam).r ≤
          ((‖coeVec G lam x‖ ^ (G.cd.ψ lam).r)⁻¹ * Hgt G lam u x) *
            ‖coeVec G lam x‖ ^ (G.cd.ψ lam).r := mul_le_mul_of_nonneg_right h hp.le
      _ = Hgt G lam u x := by field_simp

variable (G lam) in
/-- `B^t` inside `E_{λ,∞}^t`. -/
def latB (t : ℕ) : AddSubgroup (Fin t → Einf G lam) where
  carrier := {v | ∃ g : Fin t → G.E lam, (∀ l, g l ∈ intE G lam) ∧ v = coeVec G lam g}
  add_mem' := by
    rintro _ _ ⟨g, hg, rfl⟩ ⟨g', hg', rfl⟩
    exact ⟨g + g', fun l => ReducedLattice.add_mem_intE G lam (hg l) (hg' l), (coeVec_add g g').symm⟩
  zero_mem' := ⟨0, fun l => ReducedLattice.zero_mem_intE G lam, by
    funext l; exact (ReducedLattice.coeE_zero G lam).symm⟩
  neg_mem' := by
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨-g, fun l => ReducedLattice.neg_mem_intE G lam (hg l), ?_⟩
    funext l; exact (map_neg (Sec5.coeEHom G lam) (g l)).symm

theorem latB_cocpt : ∃ R : ℝ, ∀ y : Fin t → Einf G lam, ∃ v ∈ latB G lam t, ‖y - v‖ ≤ R := by
  obtain ⟨ρ, hρ0, hρ⟩ := approx_core G lam
  refine ⟨ρ, fun y => ?_⟩
  choose c hc hcy using fun l => hρ (y l)
  exact ⟨coeVec G lam c, ⟨c, hc, rfl⟩, (pi_norm_le_iff_of_nonneg hρ0.le).mpr fun l => hcy l⟩

/-- **Positive definiteness.** If `Hgt ≥ δ > 0` on `B^t ∖ 0`, then `Hgt x ≥ κ |x|^r`. -/
theorem posdef (hmax : HasMaxOrders G) {δ : ℝ} (hδ : 0 < δ)
    (hlow : ∀ g : Fin t → G.E lam, (∀ l, g l ∈ intE G lam) → g ≠ 0 → δ ≤ Hgt G lam u g) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ x : Fin t → G.E lam, κ * ‖coeVec G lam x‖ ^ (G.cd.ψ lam).r ≤
      Hgt G lam u x := by
  classical
  have : FiniteDimensional (RatFunc Fq) (G.E lam) :=
    endField_finiteDimensional_rel (G.cd.ψ lam) (G.cd.ψ_s lam)
  have := einf_properSpace G lam
  have hr1 : 1 ≤ (G.cd.ψ lam).r := (G.cd.ψ lam).r_pos
  by_contra hcon
  push Not at hcon
  have hseq : ∀ n : ℕ, ∃ y : Fin t → G.E lam, ‖coeVec G lam y‖ = 1 ∧
      Hgt G lam u y < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨x, hx⟩ := hcon (1 / ((n : ℝ) + 1)) (by positivity)
    have hx0 : x ≠ 0 := by
      rintro rfl
      have : coeVec G lam (0 : Fin t → G.E lam) = 0 := by
        funext l; exact ReducedLattice.coeE_zero G lam
      rw [this, norm_zero, zero_pow (by omega), mul_zero, Hgt_zero u hmax] at hx
      exact lt_irrefl _ hx
    obtain ⟨e, he1, hle⟩ := exists_normalize u hmax x hx0
    refine ⟨e • x, he1, ?_⟩
    have hpos : 0 < ‖coeVec G lam x‖ ^ (G.cd.ψ lam).r :=
      pow_pos (norm_pos_iff.mpr fun h => hx0 (coeVec_eq_zero h)) _
    by_contra hge
    push Not at hge
    have : 1 / ((n : ℝ) + 1) * ‖coeVec G lam x‖ ^ (G.cd.ψ lam).r ≤
        Hgt G lam u (e • x) * ‖coeVec G lam x‖ ^ (G.cd.ψ lam).r :=
      mul_le_mul_of_nonneg_right hge hpos.le
    linarith
  choose y hy1 hylt using hseq
  have hcpt : IsCompact (Metric.closedBall (0 : Fin t → Einf G lam) 1) := isCompact_closedBall _ _
  obtain ⟨u0, -, φ, hφ, hlim⟩ := hcpt.tendsto_subseq (x := fun n => coeVec G lam (y n))
    (fun n => by rw [Metric.mem_closedBall, dist_zero_right, hy1])
  have hu0 : u0 ≠ 0 := by
    rintro rfl
    have h1 := (continuous_norm.tendsto _).comp hlim
    rw [norm_zero] at h1
    have h2 : (fun n => ‖coeVec G lam (y (φ n))‖) = fun _ => (1 : ℝ) := by
      funext n; exact hy1 _
    have : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
      rw [← h2]; exact h1
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds this)
  set Sh := ∑ l, hhatBlock G lam (u l) with hS
  have hS0 : 0 ≤ Sh := Finset.sum_nonneg fun l _ => ZilberPink.Infra.FFHeight.canHeight_nonneg _ _
  set ε : ℝ := min 1 (δ / (2 * (Sh + 1))) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  obtain ⟨γ, ⟨g, hg, rfl⟩, hγ0, a, ha, hclose⟩ :=
    GammaDir.dirichlet_poly G lam (latB G lam t) latB_cocpt u0 hu0 ε hε0
  have hg0 : g ≠ 0 := by rintro rfl; apply hγ0; funext l; exact ReducedLattice.coeE_zero G lam
  have hev : ∀ᶠ n in atTop,
      ‖coeVec G lam g - coeE G (Sec5PosCurves.polyE G lam a) • coeVec G lam (y (φ n))‖ < ε := by
    have h1 : Tendsto (fun n => coeVec G lam g -
        coeE G (Sec5PosCurves.polyE G lam a) • coeVec G lam (y (φ n))) atTop
        (𝓝 (coeVec G lam g - coeE G (Sec5PosCurves.polyE G lam a) • u0)) :=
      tendsto_const_nhds.sub (hlim.const_smul _)
    exact (continuous_norm.tendsto _ |>.comp h1).eventually (gt_mem_nhds hclose)
  obtain ⟨N1, hN1⟩ := hev.exists_forall_of_atTop
  obtain ⟨N2, hN2⟩ := exists_nat_gt (absApow G lam a * 2 / δ)
  set n := max N1 N2
  have hn1 := hN1 n (le_max_left _ _)
  have hφn : (N2 : ℝ) ≤ φ n := by
    exact_mod_cast (le_max_right N1 N2).trans (hφ.id_le n)
  set yn := y (φ n)
  set d := g - Sec5PosCurves.polyE G lam a • yn with hd
  have hcd : coeVec G lam d =
      coeVec G lam g - coeE G (Sec5PosCurves.polyE G lam a) • coeVec G lam yn := by
    rw [hd, coeVec_sub, coeVec_smul]
  have hdn : ‖coeVec G lam d‖ < ε := by rw [hcd]; exact hn1
  have h1 : Hgt G lam u d ≤ ε * Sh := by
    refine (Hgt_le_norm u hmax d).trans (mul_le_mul_of_nonneg_right ?_ hS0)
    have hle1 : ‖coeVec G lam d‖ ≤ 1 := hdn.le.trans (min_le_left _ _)
    calc ‖coeVec G lam d‖ ^ (G.cd.ψ lam).r ≤ ‖coeVec G lam d‖ ^ 1 :=
          pow_le_pow_of_le_one (norm_nonneg _) hle1 hr1
      _ ≤ ε := by rw [pow_one]; exact hdn.le
  have h2 : Hgt G lam u (Sec5PosCurves.polyE G lam a • yn) ≤
      absApow G lam a * (1 / ((φ n : ℝ) + 1)) := by
    refine (Hgt_smul_le u hmax _ _).trans ?_
    have : absEAbv G lam (Sec5PosCurves.polyE G lam a) ^ (G.cd.ψ lam).r = absApow G lam a := by
      rw [← norm_coeE_eq, Sec5PosCurves.norm_coeE_polyE G lam a ha, absApow, ← pow_mul, mul_comm]
    rw [this]
    exact mul_le_mul_of_nonneg_left (hylt _).le (absApow_pos a).le
  have h3 : absApow G lam a * (1 / ((φ n : ℝ) + 1)) < δ / 2 := by
    have hA := absApow_pos (G := G) (lam := lam) a
    have hN2' : absApow G lam a * 2 / δ < (φ n : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ hδ] at hN2'
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    linarith
  have h4 : ε * Sh < δ / 2 := by
    have hεle : ε ≤ δ / (2 * (Sh + 1)) := min_le_right _ _
    calc ε * Sh ≤ δ / (2 * (Sh + 1)) * Sh := mul_le_mul_of_nonneg_right hεle hS0
      _ < δ / 2 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
  have hsum : g = d + Sec5PosCurves.polyE G lam a • yn := by rw [hd, sub_add_cancel]
  have h5 : Hgt G lam u g ≤ Hgt G lam u d + Hgt G lam u (Sec5PosCurves.polyE G lam a • yn) := by
    conv_lhs => rw [hsum]
    exact Hgt_add_le u hmax _ _
  have := hlow g hg hg0
  linarith

end

end ZilberPinkCurves.ReducedHt
