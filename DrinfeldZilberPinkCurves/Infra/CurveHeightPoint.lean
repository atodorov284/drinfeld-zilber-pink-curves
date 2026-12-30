module

public import DrinfeldZilberPinkCurves.Infra.CurveHeightGlobal
public import DrinfeldZilberPinkCurves.Infra.CurveHeightLocal
public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.Height.Canonical

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Height inequality at one point from the expansion data (`lem:curveheight`)
-/

universe v w

namespace ZilberPinkCurves.CurveHeightPoint

open ZilberPink.Infra.FFHeight TauCeti

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

theorem one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    have h1 := h i (Finset.mem_insert_self _ _)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    nlinarith

theorem single_le_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ s, 1 ≤ f i) {i : ι} (hi : i ∈ s) : f i ≤ ∏ j ∈ s, f j := by
  rw [← Finset.mul_prod_erase s f hi]
  have := one_le_prod_real (s.erase i) f fun j hj => h j (Finset.mem_of_mem_erase hj)
  have h0 : 0 ≤ f i := le_trans zero_le_one (h i hi)
  nlinarith

theorem point_height_bound (S X : Finset Kb) (a b z : Kb) (hz : z ≠ 0) {T J NB : ℕ}
    (m : Fin T → ℕ) (hm : ∀ t, 1 ≤ m t) (s₀ : ℕ) (α : Fin T → Kb) (c : ℕ → ℕ → Fin T → Kb)
    (π : Fin T → ℕ → Polynomial Kb)
    (hdeg : ∀ t, ∀ k < m t, (π t k).natDegree ≤ s₀)
    (hR1 : ∀ i ≤ NB, z * b ^ i = ∑ j ∈ Finset.range J, ∑ t, c i j t * a ^ j * α t)
    (hR2 : ∀ t, α t ^ m t + ∑ k ∈ Finset.range (m t), (π t k).eval a * α t ^ k = 0)
    (hJ : 1 ≤ J) (hXα : ∀ t, α t ∈ X) (hcS : ∀ i j t, c i j t ∈ S)
    (hπS : ∀ t k n, (π t k).coeff n ∈ S) :
    (NB : ℝ) * stdHeight Fq Kb b - 2 * ∑ s ∈ S, stdHeight Fq Kb s ≤
      ((J - 1 + s₀ : ℕ) : ℝ) * stdHeight Fq Kb a := by
  letI : Algebra Fq Kb := ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  haveI : IsScalarTower Fq (RatFunc Fq) Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := CurveHeightGlobal.height_le_of_local1 (k := Fq) (F := RatFunc Fq) (Kb := Kb)
    (IsFunctionField.ratFunc Fq) (Fintype.card Fq) (one_lt_card Fq) S X a b z hz (J - 1 + s₀) NB 2
    (by
      intro L hS hX hb ha hzL v hv
      set K : ℝ := ∏ s ∈ S.attach, max 1 (v ⟨s.1, hS s.1 s.2⟩) with hK
      have hK1 : 1 ≤ K := one_le_prod_real _ _ fun s _ => le_max_left _ _
      have hle : ∀ s (hs : s ∈ S), v ⟨s, hS s hs⟩ ≤ K := by
        intro s hs
        refine le_trans (le_max_right 1 _) ?_
        classical
        exact single_le_prod_real S.attach (fun s : S => max 1 (v ⟨s.1, hS s.1 s.2⟩))
          (fun s _ => le_max_left _ _) (Finset.mem_attach _ ⟨s, hs⟩)
      exact CurveHeightLocal.local_bound_sub L v hv m hm s₀ a b z α c π ha hb hzL
        (fun t => hX _ (hXα t)) (fun i j t => hS _ (hcS i j t)) (fun t k n => hS _ (hπS t k n))
        hdeg hR1 hR2 hJ K hK1 (fun i _ j _ t => hle _ (hcS i j t))
        (fun t k _ n => hle _ (hπS t k n)))
  exact this

end

end ZilberPinkCurves.CurveHeightPoint
