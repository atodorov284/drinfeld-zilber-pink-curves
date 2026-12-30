module

public import DrinfeldZilberPinkLowDim.Proofs.Sec7Parameters

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# `lem:parameters`(b), (c) without `|M'| ≤ 1`

`parameters_log_gen`: adapted from `ZilberPinkLowDim.Sec7Proofs.parameters_log`
(`Proofs/Sec7Parameters.lean`), with the hypothesis `|M'| ≤ 1` replaced by the bound
`|[I | M'] z| ≤ R` it was used for (the charts of `prop:bh` have `|M'| ≤ c`, not `≤ 1`).
-/

universe u v w

namespace ZilberPinkCurves.BHParamLog

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Rigid ZilberPinkLowDim.Sec7Proofs

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

variable (G : ProdModule Fq Kb)
variable {Ki : Type u} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

/-- Adapted from `ZilberPinkLowDim.Sec7Proofs.parameters_log`. -/
theorem parameters_log_gen (hG : IsNormalized G) (hmax : HasMaxOrders G) (P : PeriodData G Ki) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (k : Fin G.cd.ℓ → ℕ) (N : ∀ lam, Fin (k lam) → G.Idx lam → ℕ → Kb)
      (a : Polynomial Fq) (ch : Chart G) (M : ch.MIdx → RatFunc Fq) (δ : Polynomial Fq),
      a ≠ 0 → δ ≠ 0 →
      (∀ (r : ch.RIdx), ∃ C : Fin (k r.1) → Kb,
          (∀ i, algebraMap (RatFunc Fq) Kb (algebraMap (Polynomial Fq) (RatFunc Fq) δ) * C i ∈ endDiffs (G.cd.ψ r.1)) ∧
          ∀ z : Fin G.n → Ki, ch.rowEq (ch.Mof P (ch.ptK (Sum.elim M 0))) z r =
            ∑ i, algebraMap Kb Ki (C i) *
              ∑ j : G.Idx r.1, algebraMap Kb Ki (N r.1 i j 0) * z j.1) →
      ∀ (R : ℝ) (x' t' : Fin G.n → Kb) (z : Fin G.n → Ki), 0 ≤ R →
        IsTorsRelBasis G Kb x' k N → G.Phi Kb a t' = 0 →
        x' ∈ transl t' (idComp (kerRows G Kb N)) →
        G.expPt Ki z = embPt x' → (∀ i, ‖z i‖ ≤ R) →
        (∀ r, ‖ch.rowEq (ch.Mof P (ch.ptK (Sum.elim M 0))) z r‖ ≤ R) →
        (∃! uσ : ch.UIdx → RatFunc Fq,
          ch.rowEq (ch.Mof P (ch.ptK (Sum.elim M 0))) z =
            ch.omegaMap P (fun b => algebraMap (RatFunc Fq) Ki (uσ b))) ∧
        ∀ uσ : ch.UIdx → RatFunc Fq,
          ch.rowEq (ch.Mof P (ch.ptK (Sum.elim M 0))) z =
              ch.omegaMap P (fun b => algebraMap (RatFunc Fq) Ki (uσ b)) →
            (∀ b, ‖algebraMap (RatFunc Fq) Ki (uσ b)‖ ≤ c * R) ∧
            (∀ b, ∃ p : Polynomial Fq,
              algebraMap (Polynomial Fq) (RatFunc Fq) (δ * a) * uσ b =
                algebraMap (Polynomial Fq) (RatFunc Fq) p) ∧
            multHeightT Fq (Sum.elim M uσ) ≤ c * (1 + R) ^ c *
              (multHeightT Fq M * (Fintype.card Fq : ℝ) ^ δ.natDegree *
                (Fintype.card Fq : ℝ) ^ a.natDegree) ^ c := by
  obtain ⟨c₂, hc₂, hnorm⟩ := exists_norm_le_omega G P
  have hq1 : (1 : ℝ) < Fintype.card Fq := ZilberPink.Infra.FFHeight.one_lt_card Fq
  refine ⟨1 + c₂, by linarith, ?_⟩
  intro k N a ch M δ ha hδ hrows R x' t' z hR hN ht hx hz hzR hrb
  set Mp := ch.Mof P (ch.ptK (Sum.elim M 0)) with hMp
  choose C hCδ hCrow using hrows
  have hlat : ∀ r : ch.RIdx, polyToKi (δ * a) * ch.rowEq Mp z r ∈
      periodLattice (Ki := Ki) (G.cd.ψ r.1) := fun r =>
    rowEq_mul_mem_periodLattice G hG N a δ ch Mp r (C r) (hCδ r) x' t' z (hCrow r z) hN ht hx hz
  have hcoord : ∀ r : ch.RIdx, ∃ p : Fin (G.cd.ψ r.1).r → Polynomial Fq,
      polyToKi (δ * a) * ch.rowEq Mp z r = ∑ j, polyToKi (p j) * P.ω r.1 j :=
    fun r => ((P.hω r.1).2 _ (hlat r)).exists
  choose p hp using hcoord
  have hδa : δ * a ≠ 0 := mul_ne_zero hδ ha
  set ιA : Polynomial Fq →+* RatFunc Fq := algebraMap (Polynomial Fq) (RatFunc Fq)
  set ι : RatFunc Fq →+* Ki := algebraMap (RatFunc Fq) Ki
  have hdA : ιA (δ * a) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hδa
  have hιdA : ι (ιA (δ * a)) ≠ 0 := (map_ne_zero_iff _ ι.injective).mpr hdA
  have hpk : ∀ f : Polynomial Fq, polyToKi f = ι (ιA f) := fun _ => rfl
  -- every solution has `δ a u = p`
  have hsol : ∀ uσ : ch.UIdx → RatFunc Fq,
      ch.rowEq Mp z = ch.omegaMap P (fun b => ι (uσ b)) →
      ∀ b : ch.UIdx, ιA (δ * a) * uσ b = ιA (p ⟨b.1, b.2.1⟩ b.2.2) := by
    intro uσ huσ b
    obtain ⟨lam, i, j⟩ := b
    have hr := congrFun huσ ⟨lam, i⟩
    simp only [Chart.omegaMap] at hr
    have := omega_injective G P lam (fun j => ιA (δ * a) * uσ ⟨lam, i, j⟩)
      (fun j => ιA (p ⟨lam, i⟩ j)) (by
        calc ∑ j, P.ω lam j * ι (ιA (δ * a) * uσ ⟨lam, i, j⟩)
            = ι (ιA (δ * a)) * ∑ j, P.ω lam j * ι (uσ ⟨lam, i, j⟩) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
              rw [map_mul]; ring
          _ = polyToKi (δ * a) * ch.rowEq Mp z ⟨lam, i⟩ := by rw [hr, hpk]
          _ = ∑ j, polyToKi (p ⟨lam, i⟩ j) * P.ω lam j := hp ⟨lam, i⟩
          _ = ∑ j, P.ω lam j * ι (ιA (p ⟨lam, i⟩ j)) :=
              Finset.sum_congr rfl fun j _ => by rw [hpk, mul_comm])
    exact congrFun this j
  set u₀ : ch.UIdx → RatFunc Fq := fun b => ιA (p ⟨b.1, b.2.1⟩ b.2.2) / ιA (δ * a)
  have hu₀ : ch.rowEq Mp z = ch.omegaMap P (fun b => ι (u₀ b)) := by
    funext r
    obtain ⟨lam, i⟩ := r
    simp only [Chart.omegaMap, u₀, map_div₀]
    have h := hp ⟨lam, i⟩
    rw [hpk] at h
    apply mul_left_cancel₀ hιdA
    rw [h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hpk]; field_simp
  refine ⟨⟨u₀, hu₀, fun uσ huσ => funext fun b => ?_⟩, fun uσ huσ => ?_⟩
  · have := hsol uσ huσ b
    simp only [u₀]
    rw [eq_div_iff hdA, mul_comm, this]
  have hbound : ∀ b : ch.UIdx, ‖ι (uσ b)‖ ≤ c₂ * R := by
    intro b
    obtain ⟨lam, i, j⟩ := b
    have hr := congrFun huσ ⟨lam, i⟩
    simp only [Chart.omegaMap] at hr
    calc ‖ι (uσ ⟨lam, i, j⟩)‖ ≤ c₂ * ‖∑ j, P.ω lam j * ι (uσ ⟨lam, i, j⟩)‖ :=
          hnorm lam (fun j => uσ ⟨lam, i, j⟩) j
      _ = c₂ * ‖ch.rowEq Mp z ⟨lam, i⟩‖ := by rw [hr]
      _ ≤ c₂ * R := mul_le_mul_of_nonneg_left (hrb _) hc₂.le
  refine ⟨fun b => (hbound b).trans (mul_le_mul_of_nonneg_right (by linarith) hR),
    fun b => ⟨p ⟨b.1, b.2.1⟩ b.2.2, hsol uσ huσ b⟩, ?_⟩
  -- heights
  set Q : ℝ := (Fintype.card Fq : ℝ) ^ δ.natDegree * (Fintype.card Fq : ℝ) ^ a.natDegree
  have hQ : (Fintype.card Fq : ℝ) ^ (δ * a).natDegree = Q := by
    rw [Polynomial.natDegree_mul hδ ha, pow_add]
  have hQ1 : 1 ≤ Q := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq1.le) (one_le_pow₀ hq1.le)
  set HM := multHeightT Fq M
  have hHM : 1 ≤ HM := le_max_left _ _
  set X : ℝ := (1 + c₂) * (1 + R) * (HM * Q)
  have hX1 : 1 ≤ (1 + c₂) * (1 + R) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hHMQ : 1 ≤ HM * Q := one_le_mul_of_one_le_of_one_le hHM hQ1
  have hHX : HM ≤ X := by
    calc HM = 1 * (HM * 1) := by ring
      _ ≤ (1 + c₂) * (1 + R) * (HM * Q) :=
          mul_le_mul hX1 (mul_le_mul_of_nonneg_left hQ1 (by linarith)) (by positivity) (by positivity)
  have hterm : ∀ b : ch.UIdx, (Fintype.card Fq : ℝ) ^
      max (uσ b).num.natDegree (uσ b).denom.natDegree ≤ X := by
    intro b
    refine (pow_max_num_denom_le (δ * a) (p ⟨b.1, b.2.1⟩ b.2.2) hδa (uσ b)
      (hsol uσ huσ b)).trans (max_le ?_ ?_)
    · have hpn : (Fintype.card Fq : ℝ) ^ (p ⟨b.1, b.2.1⟩ b.2.2).natDegree ≤
          Q * (1 + c₂ * R) := by
        have hcR : 0 ≤ c₂ * R := mul_nonneg hc₂.le hR
        by_cases hp0 : p ⟨b.1, b.2.1⟩ b.2.2 = 0
        · rw [hp0, Polynomial.natDegree_zero, pow_zero]
          nlinarith
        have hle : (Fintype.card Fq : ℝ) ^ (p ⟨b.1, b.2.1⟩ b.2.2).natDegree ≤ Q * (c₂ * R) := by
          rw [← CinfField.norm_algebraMap_polynomial (K := Ki) _ hp0, ← hQ,
            ← CinfField.norm_algebraMap_polynomial (K := Ki) _ hδa]
          change ‖ι (ιA _)‖ ≤ ‖ι (ιA (δ * a))‖ * (c₂ * R)
          rw [← hsol uσ huσ b, map_mul, norm_mul]
          exact mul_le_mul_of_nonneg_left (hbound b) (norm_nonneg _)
        nlinarith
      refine hpn.trans ?_
      have : 1 + c₂ * R ≤ (1 + c₂) * (1 + R) := by nlinarith
      calc Q * (1 + c₂ * R) ≤ Q * ((1 + c₂) * (1 + R)) := mul_le_mul_of_nonneg_left this (by linarith)
        _ ≤ HM * Q * ((1 + c₂) * (1 + R)) := by nlinarith
        _ = X := by ring
    · rw [hQ]
      calc Q = 1 * (1 * Q) := by ring
        _ ≤ (1 + c₂) * (1 + R) * (HM * Q) :=
            mul_le_mul hX1 (mul_le_mul_of_nonneg_right hHM (by linarith)) (by positivity)
              (by positivity)
  have hX : multHeightT Fq (Sum.elim M uσ) ≤ X := by
    refine max_le (le_trans hX1 (by nlinarith)) (Real.iSup_le (fun b => ?_) (by positivity))
    rcases b with b | b
    · exact (le_trans (le_ciSup (Set.finite_range _).bddAbove b) (le_max_right _ _)).trans hHX
    · exact hterm b
  refine hX.trans ?_
  have hc1 : (1 : ℝ) ≤ 1 + c₂ := by linarith
  have h1 : 1 + R ≤ (1 + R) ^ (1 + c₂) := Real.self_le_rpow_of_one_le (by linarith) hc1
  have h2 : HM * Q ≤ (HM * Q) ^ (1 + c₂) := Real.self_le_rpow_of_one_le hHMQ hc1
  have hHMQ' : HM * Q = HM * (Fintype.card Fq : ℝ) ^ δ.natDegree *
      (Fintype.card Fq : ℝ) ^ a.natDegree := by ring
  rw [← hHMQ']
  calc X = (1 + c₂) * (1 + R) * (HM * Q) := rfl
    _ ≤ (1 + c₂) * (1 + R) ^ (1 + c₂) * (HM * Q) ^ (1 + c₂) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (by linarith)) h2 (by positivity)
        positivity

end

end ZilberPinkCurves.BHParamLog
