module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkCurves.Infra.Stmts
public import DrinfeldZilberPinkLowDim.Proofs.Sec7FinitePres
public import DrinfeldZilberPinkLowDim.Proofs.Sec7BKBall
public import DrinfeldZilberPinkLowDim.Infra.ConvSubst
public import DrinfeldZilberPinkLowDim.Proofs.Sec5ContinuityGen
public import DrinfeldZilberPinkCurves.Proofs.BHIso
public import TauCeti.RingTheory.MvPowerSeries.Rescale
public import TauCeti.Algebra.Field.Fin.Tuple
public import TauCeti.Algebra.Group.ForwardDiff
public import TauCeti.Algebra.Group.Hom.Instances
public import TauCeti.Algebra.Group.Hom.Lift
public import TauCeti.Algebra.MvPolynomial.Fin.Three
public import TauCeti.Algebra.MvPolynomial.Fin.Two
public import TauCeti.Algebra.MvPolynomial.Monomial
public import TauCeti.Algebra.Ring.Submonoid
public import TauCeti.Analysis.Normed.Group.OpenMapping
public import TauCeti.Analysis.Normed.Group.Ultra
public import TauCeti.Analysis.Normed.Monoid.MulUnit
public import TauCeti.Analysis.Normed.Ring.Basic
public import TauCeti.Analysis.Normed.Ring.MulUnit
public import TauCeti.Analysis.Normed.Ring.Ultra
public import TauCeti.Data.Fin.Sum
public import TauCeti.Data.Finsupp.Fin
public import TauCeti.Data.Finsupp.MonomialOrder.Basic
public import TauCeti.Data.Finsupp.Order
public import TauCeti.Data.Finsupp.Sum
public import TauCeti.Data.Finsupp.Weight
public import TauCeti.Order.Filter.Cofinite.Lift
public import TauCeti.Order.Filter.ZeroAndBoundedAtFilter
public import TauCeti.RingTheory.Huber.Bounded
public import TauCeti.RingTheory.Huber.PowerBounded
public import TauCeti.RingTheory.Huber.Restricted.PowerSeries
public import TauCeti.RingTheory.Huber.WeightedEval.Basic
public import TauCeti.RingTheory.Huber.WeightedEval.Map
public import TauCeti.RingTheory.Huber.WeightedEval.Mul
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Basic
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
public import TauCeti.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Initial.Weight
public import TauCeti.RingTheory.MvPolynomial.Rescale
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.MvPowerSeries.Convolution
public import TauCeti.RingTheory.MvPowerSeries.Equiv
public import TauCeti.RingTheory.MvPowerSeries.Rename
public import TauCeti.RingTheory.MvPowerSeries.Substitution
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Basic
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Map
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Basic
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Norm
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Sum
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Sum
public import TauCeti.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.Polynomial.Pochhammer
public import TauCeti.RingTheory.RootsOfUnity.Basic
public import TauCeti.Topology.Algebra.Module.Bounded
public import TauCeti.Topology.Algebra.Module.Submodule
public import TauCeti.Topology.Algebra.Nonarchimedean.Absorption
public import TauCeti.Topology.LiftTendstoCofinite
public import TauCeti.Topology.Order.OrderClosed
import all TauCeti.RingTheory.MvPowerSeries.TateAlgebra.AnalyticSubst
import all Mathlib.Analysis.Normed.Field.WithAbs

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

/-!
# `prop:pos`, step 2: the application of `lem:openmap` (leaf P-POS, `weierstrass-opus`)

`openmap_step_proof` discharges `ZilberPinkCurves.Pos.openmap_step` (stated with explicit sums).
Route (manuscript, proof of `prop:pos`, second paragraph): recentre the chart at `z_0` and rescale
by a small `π` (`exists_recenter`), put `F(w) = ι(b)(L(z_0 + π w) - L(z_0))` and
`F_N(w) = θ^{-N} ι(m_N)(L(z_0 + π w) - L(z_0))`, and apply `OpenmapStmt`. The only input not
proved here is `norm_iotaE_sub_le` (`ι` is an isometry on `E_λ`, unique place above `∞`).
-/

universe u v w z

namespace ZilberPinkCurves.PosOpenmap

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5

noncomputable section

section Recenter

variable {Ki : Type*} [NormedField Ki] [IsUltrametricDist Ki] [CompleteSpace Ki]

/-- Evaluation at `0` is the constant coefficient. -/
theorem evalPS_zero_pt {d : ℕ} (f : MvPowerSeries (Fin d) Ki) :
    evalPS f 0 = MvPowerSeries.constantCoeff f := by
  unfold evalPS
  rw [tsum_eq_single 0]
  · simp
  · intro e he
    obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
      by_contra h; push Not at h; exact he (Finsupp.ext h)
    rw [Finsupp.prod, Finset.prod_eq_zero (i := i) (Finsupp.mem_support_iff.2 hi)
      (by simp [zero_pow hi]), mul_zero]

/-- **Recentring and rescaling** a restricted series on the unit polydisc. -/
theorem exists_recenter {d : ℕ}
    (f : MvPowerSeries (Fin d) Ki) (hf : MvPowerSeries.IsRestricted (fun _ => (1 : ℝ)) f)
    (z₀ : Fin d → Ki) (hz₀ : z₀ ∈ unitBall Ki d) (π : Ki) (hπ0 : π ≠ 0) (hπ : ‖π‖ ≤ 1) :
    ∃ g : MvPowerSeries (Fin d) Ki, MvPowerSeries.IsRestricted (fun _ => (1 : ℝ)) g ∧
      ∀ w ∈ unitBall Ki d, evalPS g w = evalPS f (z₀ + π • w) := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hcc : ∀ i, ‖(z₀ - 0) i‖ ≤ 1 := fun i => by simpa using hz₀ i
  set g₁ := TauCeti.MvPowerSeries.restrictedTranslate (z₀ - 0) hcc
    (⟨f, hf⟩ : polydiscRing Ki (fun _ : Fin d => (1 : ℝ)))
  have hg₁ : ∀ u : Fin d → Ki, (∀ i, ‖u i‖ ≤ 1) →
      evalPS (g₁ : MvPowerSeries (Fin d) Ki) u = evalPS f (z₀ + u) := by
    intro u hu
    have := Sec7FinitePres.evalPS_translate (0 : Fin d → Ki) z₀ hcc
      (⟨f, hf⟩ : polydiscRing Ki (fun _ : Fin d => (1 : ℝ))) (z₀ + u)
      (fun i => by simpa using hu i)
    rw [show z₀ + u - z₀ = u by abel, show z₀ + u - (0 : Fin d → Ki) = z₀ + u from sub_zero _]
      at this
    exact this
  refine ⟨MvPowerSeries.rescale (fun _ => π) (g₁ : MvPowerSeries (Fin d) Ki), ?_, ?_⟩
  · refine (MvPowerSeries.isRestricted_rescale_iff (fun _ => π)
      (fun _ => (TauCeti.isNormMulUnit_iff_isUnit _).mpr (IsUnit.mk0 _ hπ0))
      (fun _ => mul_one _) _).mpr ?_
    exact TauCeti.MvPowerSeries.isRestricted_of_le g₁.2 (fun _ => norm_nonneg _) (fun _ => hπ)
  · intro w hw
    rw [Sec7BKBall.evalPS_rescale, hg₁]
    · rfl
    · intro i
      simp only [Pi.mul_apply, norm_mul]
      exact (mul_le_mul hπ (hw i) (norm_nonneg _) zero_le_one).trans (by norm_num)

end Recenter

section Main

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb)

set_option synthInstance.maxHeartbeats 400000 in
/-- **`ι` is an isometry on `E_λ`** (from `BHIso.norm_algebraMap_eq_absE_proof`). For `y ∈ E_{λ,∞}` and `x ∈ E_λ`,
`|ι(y) - x| ≤ |y - x|` in `C_∞`.

Route: the norm of `Ki` restricted to `E_λ ⊆ k̄ ⊆ Ki` is an absolute value extending `|·|_∞` on
`k` (`CinfField`: `|θ| = q`, `|c| = 1` on `𝔽_q^×`, ultrametric). The infinite place has a unique
extension to `E_λ` (`Sec5.minpoly_map_kinf_irreducible`), so this restriction is `absE`
(`Sec5.absE_eq_spectralNorm`, spectral norm on the closure of `k(x)` in `Ki`, Mathlib
`spectralNorm_unique`). Hence `x ↦ x` is an isometry `(E_λ, absEAbv) → Ki`, uniformly continuous,
and its extension `iotaE` to the completion is an additive isometry agreeing with it on `E_λ`. -/
theorem norm_iotaE_sub_le {Ki : Type*} [NormedField Ki] [IsUltrametricDist Ki]
    [Algebra (RatFunc Fq) Ki] [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]
    (lam : Fin G.cd.ℓ) (y : Einf G lam) (x : G.E lam) :
    ‖iotaE G Ki lam y - algebraMap Kb Ki (x : Kb)‖ ≤ ‖y - coeE G x‖ := by
  classical
  have : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  have : FiniteDimensional (RatFunc Fq) (endField (G.cd.ψ lam)) :=
    endField_finiteDimensional_rel (G.cd.ψ lam) (G.cd.ψ_s lam)
  set v := absEAbv G lam
  set ι0 : WithAbs v → Ki := fun a => algebraMap Kb Ki ((WithAbs.ofAbs a : G.E lam) : Kb) with hι0
  have hsub : ∀ a b : WithAbs v, ι0 a - ι0 b = ι0 (a - b) := fun a b => by
    simp [ι0, WithAbs.ofAbs_sub]
  have hnorm : ∀ a : WithAbs v, ‖ι0 a‖ = ‖a‖ := fun a => by
    rw [WithAbs.norm_eq_apply_ofAbs]
    exact BHIso.norm_algebraMap_eq_absE_proof (G.cd.ψ lam) (G.cd.ψ_s lam) _ (WithAbs.ofAbs a).2
  have huc : UniformContinuous ι0 := by
    refine Metric.uniformContinuous_iff.2 fun ε hε => ⟨ε, hε, fun {a b} h => ?_⟩
    rw [dist_eq_norm, hsub, hnorm, ← dist_eq_norm]
    exact h
  have key : ∀ Y : UniformSpace.Completion (WithAbs v),
      ‖UniformSpace.Completion.extension ι0 Y - ι0 (WithAbs.toAbs v x)‖ ≤
        ‖Y - ((WithAbs.toAbs v x : WithAbs v) : UniformSpace.Completion (WithAbs v))‖ := by
    intro Y
    induction Y using UniformSpace.Completion.induction_on with
    | hp =>
      refine isClosed_le ?_ ?_
      · exact (UniformSpace.Completion.continuous_extension.sub continuous_const).norm
      · exact (continuous_id.sub continuous_const).norm
    | ih a =>
      rw [UniformSpace.Completion.extension_coe huc, hsub, hnorm,
        ← UniformSpace.Completion.coe_sub, UniformSpace.Completion.norm_coe]
  have h := key (AbsoluteValue.Completion.toCompletion y)
  rw [← AbsoluteValue.Completion.norm_toCompletion, map_sub]
  exact h

/-- A finite linear combination of restricted series is restricted, and evaluates termwise. -/
theorem sum_smul_restricted' {Ki : Type*} [NormedField Ki] [IsUltrametricDist Ki] [CompleteSpace Ki]
    {d : ℕ} {α : Type*} (S : Finset α) (c : α → Ki) (Q : α → MvPowerSeries (Fin d) Ki)
    (hQ : ∀ a, MvPowerSeries.IsRestricted (fun _ => (1 : ℝ)) (Q a)) :
    MvPowerSeries.IsRestricted (fun _ => (1 : ℝ)) (∑ a ∈ S, c a • Q a) ∧
      ∀ z ∈ unitBall Ki d, evalPS (∑ a ∈ S, c a • Q a) z = ∑ a ∈ S, c a * evalPS (Q a) z := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h0 := MvPowerSeries.isRestricted_zero (R := Ki) (fun _ : Fin d => (1 : ℝ))
    refine ⟨by simpa using h0, fun z _ => ?_⟩
    simp [evalPS]
  | insert a S ha ih =>
    obtain ⟨hr, he⟩ := ih
    have hca : MvPowerSeries.IsRestricted (fun _ => (1 : ℝ)) (c a • Q a) :=
      MvPowerSeries.IsRestricted.smul (c a) (hQ a)
    refine ⟨?_, fun z hz => ?_⟩
    · rw [Finset.sum_insert ha]
      exact MvPowerSeries.IsRestricted.add hca hr
    · rw [Finset.sum_insert ha, Finset.sum_insert ha,
        Rigid.evalPS_add_of_isRestricted hca hr z hz, he z hz]
      congr 1
      unfold evalPS
      simp only [MvPowerSeries.coeff_smul, smul_eq_mul, mul_assoc]
      exact tsum_mul_left

/-- `θ^{-N} m` in `C_∞`. -/
theorem algebraMap_tInv_mul {Ki : Type*} [Field Ki] [Algebra (RatFunc Fq) Ki] [Algebra Kb Ki]
    [IsScalarTower (RatFunc Fq) Kb Ki] (lam : Fin G.cd.ℓ) (N : ℕ) (x : G.E lam) :
    algebraMap Kb Ki ((Sec5.tInvEB G lam N * x : G.E lam) : Kb) =
      (theta Fq Ki ^ N)⁻¹ * algebraMap Kb Ki (x : Kb) := by
  rw [IntermediateField.coe_mul, map_mul]
  congr 1
  show algebraMap Kb Ki (algebraMap (RatFunc Fq) Kb ((RatFunc.X ^ N)⁻¹)) = _
  rw [← IsScalarTower.algebraMap_apply, map_inv₀, map_pow]
  rfl

/-- **Step 2 of `prop:pos`**: the application of `lem:openmap`. -/
theorem openmap_step_proof (hom : OpenmapStmt.{z}) {Ki : Type z} [NormedField Ki]
    [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki] [CinfField Fq Ki] [Algebra Kb Ki]
    [IsScalarTower (RatFunc Fq) Kb Ki] (d : ℕ) (L : Fin G.n → MvPowerSeries (Fin d) Ki)
    (hLr : ∀ i, MvPowerSeries.IsRestricted (fun _ => (1 : ℝ)) (L i))
    {ι : Type} [Fintype ι] (hι : Fintype.card ι = d) (blk : ι → Fin G.cd.ℓ)
    (b : ∀ k, G.Idx (blk k) → Einf G (blk k)) (z₀ : Fin d → Ki) (hz₀ : z₀ ∈ unitBall Ki d)
    (ρ₀ : ℝ) (hρ₀ : 0 < ρ₀)
    (hiso : ∀ z ∈ unitBall Ki d, (∀ i, ‖z i - z₀ i‖ ≤ ρ₀) →
      (∀ k, ∑ j, iotaE G Ki (blk k) (b k j) * evalPS (L j.1) z =
        ∑ j, iotaE G Ki (blk k) (b k j) * evalPS (L j.1) z₀) → z = z₀)
    (ρ : ℝ) (m : ℕ → ∀ k, G.Idx (blk k) → G.E (blk k))
    (hm : ∀ N k i, ‖b k i - coeE G (Sec5.tInvEB G (blk k) N * m N k i)‖ ≤
      ρ * (Fintype.card Fq : ℝ) ^ (-(N : ℤ))) :
    ∃ ε : Ki, ε ≠ 0 ∧ ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ t : ι → Ki, (∀ k, ‖t k‖ ≤ 1) →
      ∃ w ∈ unitBall Ki d, ∀ k,
        (∑ j, algebraMap Kb Ki (m N k j : Kb) * evalPS (L j.1) w) -
          ∑ j, algebraMap Kb Ki (m N k j : Kb) * evalPS (L j.1) z₀ =
            theta Fq Ki ^ N * ε * t k := by
  classical
  have : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  have : IsAlgClosed Ki := CinfField.algClosed (Fq := Fq)
  have hq1 : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
  have hθn : ‖theta Fq Ki‖ = Fintype.card Fq := CinfField.norm_theta (Fq := Fq) (K := Ki)
  have hθ0 : theta Fq Ki ≠ 0 := fun h0 => by rw [h0, norm_zero] at hθn; linarith
  let _ : NontriviallyNormedField Ki := NontriviallyNormedField.ofNormNeOne
    ⟨theta Fq Ki, hθ0, by rw [hθn]; exact ne_of_gt hq1⟩
  -- a small rescaling factor
  obtain ⟨π, hπ0, hπ1⟩ := NormedField.exists_norm_lt Ki (lt_min one_pos hρ₀)
  have hπne : π ≠ 0 := norm_pos_iff.1 hπ0
  choose g hgr hge using fun j => exists_recenter (L j) (hLr j) z₀ hz₀ π hπne
    (hπ1.le.trans (min_le_left _ _))
  -- `G_j(w) = L_j(z_0 + π w) - L_j(z_0)`
  set G0 : Fin G.n → MvPowerSeries (Fin d) Ki := fun j =>
    g j - MvPowerSeries.C (MvPowerSeries.constantCoeff (g j))
  have hG0r : ∀ j, MvPowerSeries.IsRestricted (fun _ => (1 : ℝ)) (G0 j) := fun j =>
    (hgr j).sub (MvPowerSeries.isRestricted_C _ _)
  have hG0c : ∀ j, MvPowerSeries.constantCoeff (G0 j) = 0 := fun j => by simp [G0]
  have hball0 : (0 : Fin d → Ki) ∈ unitBall Ki d := fun i => by simp
  have hG0e : ∀ j, ∀ w ∈ unitBall Ki d,
      evalPS (G0 j) w = evalPS (L j) (z₀ + π • w) - evalPS (L j) z₀ := by
    intro j w hw
    have hC : evalPS (MvPowerSeries.C (MvPowerSeries.constantCoeff (g j))) w =
        MvPowerSeries.constantCoeff (g j) := by
      rw [← MvPolynomial.coe_C, Rigid.evalPS_coe_poly', MvPolynomial.eval_C]
    have h0 := hge j 0 hball0
    rw [smul_zero, add_zero, evalPS_zero_pt] at h0
    simp only [G0, sub_eq_add_neg]
    rw [Rigid.evalPS_add_of_isRestricted (hgr j) (MvPowerSeries.isRestricted_C _ _).neg w hw]
    have hneg : ∀ f : MvPowerSeries (Fin d) Ki, evalPS (-f) w = -evalPS f w := fun f => by
      unfold evalPS
      simp only [map_neg, neg_mul]
      exact tsum_neg
    rw [hneg, hC, hge j w hw, ← h0]
  -- bounded coefficients
  have hbdd : ∀ j, ∃ B : ℝ, ∀ e, ‖MvPowerSeries.coeff e (G0 j)‖ ≤ B := fun j => by
    have ht := hG0r j
    unfold MvPowerSeries.IsRestricted at ht
    simp only [one_pow, Finsupp.prod, Finset.prod_const_one, mul_one] at ht
    obtain ⟨B, hB⟩ := ht.bddAbove_range_of_cofinite
    exact ⟨B, fun e => hB ⟨e, rfl⟩⟩
  choose B hB using hbdd
  set BB : ℝ := 1 + ∑ j, |B j|
  have hBB : ∀ j e, ‖MvPowerSeries.coeff e (G0 j)‖ ≤ BB := fun j e => by
    have := Finset.single_le_sum (f := fun j => |B j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)
    have := le_abs_self (B j)
    have := hB j e
    simp only [BB]; linarith
  have hBBpos : 0 < BB := by
    have := Finset.sum_nonneg (s := Finset.univ) (fun j _ => abs_nonneg (B j)); simp only [BB]
    linarith
  -- the maps `F`, `F_N` on `Fin d`
  let e : Fin d ≃ ι := (Fintype.equivFinOfCardEq hι).symm
  set cN : ℕ → ∀ k, G.Idx (blk k) → Ki := fun N k j =>
    (theta Fq Ki ^ N)⁻¹ * algebraMap Kb Ki (m N k j : Kb)
  set F : Fin d → MvPowerSeries (Fin d) Ki := fun i =>
    ∑ j : G.Idx (blk (e i)), iotaE G Ki (blk (e i)) (b (e i) j) • G0 j.1
  set FN : ℕ → Fin d → MvPowerSeries (Fin d) Ki := fun N i =>
    ∑ j : G.Idx (blk (e i)), cN N (e i) j • G0 j.1
  have hF := fun i => sum_smul_restricted' (Finset.univ : Finset (G.Idx (blk (e i))))
    (fun j => iotaE G Ki (blk (e i)) (b (e i) j)) (fun j => G0 j.1) (fun j => hG0r j.1)
  have hFN := fun N i => sum_smul_restricted' (Finset.univ : Finset (G.Idx (blk (e i))))
    (fun j => cN N (e i) j) (fun j => G0 j.1) (fun j => hG0r j.1)
  have hcN : ∀ N k j, ‖cN N k j - iotaE G Ki (blk k) (b k j)‖ ≤
      ρ * (Fintype.card Fq : ℝ) ^ (-(N : ℤ)) := by
    intro N k j
    simp only [cN]
    rw [← algebraMap_tInv_mul G, norm_sub_rev]
    exact (norm_iotaE_sub_le G (blk k) (b k j) _).trans (hm N k j)
  obtain ⟨ε, hε, N₀, hsurj⟩ := hom Ki d F FN (fun i => (hF i).1) (fun N i => (hFN N i).1)
    (fun i => by simp [F, map_sum, hG0c])
    (fun N i => by simp [FN, map_sum, hG0c])
    (by
      intro w hw hw0
      have hz : z₀ + π • w ∈ unitBall Ki d := fun i => by
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hz₀ i) ?_)
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
        exact (mul_le_mul (hπ1.le.trans (min_le_left _ _)) (hw i) (norm_nonneg _) zero_le_one).trans
          (by norm_num)
      have heq := hiso (z₀ + π • w) hz (fun i => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, norm_mul]
        exact (mul_le_mul (hπ1.le.trans (min_le_right _ _)) (hw i) (norm_nonneg _) hρ₀.le).trans
          (by rw [mul_one])) (fun k => by
        obtain ⟨i, rfl⟩ := e.surjective k
        have h1 := hw0 i
        rw [(hF i).2 w hw] at h1
        simp only [hG0e _ w hw, mul_sub, Finset.sum_sub_distrib] at h1
        exact sub_eq_zero.1 h1)
      have : π • w = 0 := by
        have := congrArg (fun z => z - z₀) heq
        simpa using this
      exact (smul_eq_zero.1 this).resolve_left hπne)
    (by
      intro η hη
      obtain ⟨N₁, hN₁⟩ := pow_unbounded_of_one_lt (ρ * BB / η) hq1
      refine ⟨N₁, fun N hN i ex => ?_⟩
      have hdiff : MvPowerSeries.coeff ex (FN N i) - MvPowerSeries.coeff ex (F i) =
          ∑ j : G.Idx (blk (e i)), (cN N (e i) j - iotaE G Ki (blk (e i)) (b (e i) j)) *
            MvPowerSeries.coeff ex (G0 j.1) := by
        simp only [FN, F, map_sum, MvPowerSeries.coeff_smul, smul_eq_mul, sub_mul,
          Finset.sum_sub_distrib]
      have hqN : ρ * BB * (Fintype.card Fq : ℝ) ^ (-(N : ℤ)) ≤ η := by
        have h1 : ρ * BB < η * (Fintype.card Fq : ℝ) ^ N₁ := by
          rw [div_lt_iff₀ hη] at hN₁; linarith
        have h2 : (Fintype.card Fq : ℝ) ^ N₁ ≤ (Fintype.card Fq : ℝ) ^ N :=
          pow_le_pow_right₀ hq1.le hN
        have hqpos : (0 : ℝ) < (Fintype.card Fq : ℝ) ^ N := by positivity
        rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_iff₀ hqpos]
        nlinarith
      rw [hdiff]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hη.le fun j _ => ?_
      rw [norm_mul]
      have h1 := hcN N (e i) j
      calc ‖cN N (e i) j - iotaE G Ki (blk (e i)) (b (e i) j)‖ *
            ‖MvPowerSeries.coeff ex (G0 j.1)‖
          ≤ (ρ * (Fintype.card Fq : ℝ) ^ (-(N : ℤ))) * BB :=
            mul_le_mul h1 (hBB _ _) (norm_nonneg _) ((norm_nonneg _).trans h1)
        _ = ρ * BB * (Fintype.card Fq : ℝ) ^ (-(N : ℤ)) := by ring
        _ ≤ η := hqN)
  refine ⟨ε, hε, N₀, fun N hN t ht => ?_⟩
  obtain ⟨w, hw, hwe⟩ := hsurj N hN (fun i => t (e i)) (fun i => ht _)
  refine ⟨z₀ + π • w, fun i => ?_, fun k => ?_⟩
  · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hz₀ i) ?_)
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
    exact (mul_le_mul (hπ1.le.trans (min_le_left _ _)) (hw i) (norm_nonneg _) zero_le_one).trans
      (by norm_num)
  · obtain ⟨i, rfl⟩ := e.surjective k
    have h1 := hwe i
    rw [(hFN N i).2 w hw] at h1
    simp only [cN, hG0e _ w hw, mul_assoc, ← Finset.mul_sum, mul_sub, Finset.sum_sub_distrib] at h1
    have hθN : theta Fq Ki ^ N ≠ 0 := pow_ne_zero _ hθ0
    rw [mul_assoc, ← h1, ← mul_sub, ← mul_assoc, mul_inv_cancel₀ hθN, one_mul]

end Main

end

end ZilberPinkCurves.PosOpenmap
