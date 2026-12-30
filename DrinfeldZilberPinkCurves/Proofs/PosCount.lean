module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkLowDim.Infra.Sec7ParamLog
public import DrinfeldZilberPinkLowDim.Infra.Sec7PeriodData
public import DrinfeldZilberPinkLowDim.Infra.KinfPeriods
public import DrinfeldZilberPinkLowDim.Proofs.Sec5TwoIneqB
public import DrinfeldZilberPinkLowDim.Proofs.SmallLog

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
# `prop:pos`, step 3: the period count (leaf P-POS, `weierstrass-opus`)

`count_step_proof` discharges `ZilberPinkCurves.Pos.count_step` (stated with the explicit sums in
place of `Pos.hRowK`). Route (manuscript, proof of `prop:pos`, third paragraph):

* `exists_small_periods`: for an `A`-basis `ω` of `Λ_ψ` and `ε ≠ 0` there is `C` such that for
  `N ≥ C` at least `q^{r(N - C)}` periods have norm `≤ |ε| q^N` (the `∑ a_l ω_l`, `deg a_l < N-C+1`).
* `f_{m}(e_{G'}(u)) = e_ψ(ι(m) u)` (`Rigid.expVal_endo`, `Sec5TwoIneqB.algHom_rowPolyB`).
* local logarithms (`Rigid.exists_local_inverse`), and the surjectivity from `openmap_step`.
-/

universe u v w

namespace ZilberPinkCurves.PosCount

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Rigid ZilberPinkLowDim.Sec5

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]

section Periods

variable {Ki : Type*} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

/-- The polynomial `∑_{i < m} a_i X^i`. -/
def polyOf {m : ℕ} (a : Fin m → Fq) : Polynomial Fq := ∑ i, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)

theorem polyOf_injective {m : ℕ} : Function.Injective (polyOf (Fq := Fq) (m := m)) := by
  intro a b h
  funext i
  have := congrArg (fun p : Polynomial Fq => p.coeff i) h
  simpa [polyOf, _root_.Polynomial.finsetSum_coeff, _root_.Polynomial.coeff_C_mul, _root_.Polynomial.coeff_X_pow,
    Fin.val_eq_val] using this

theorem norm_polyToKi_polyOf_le {m : ℕ} (a : Fin m → Fq) :
    ‖polyToKi (Ki := Ki) (polyOf a)‖ ≤ (Fintype.card Fq : ℝ) ^ m := by
  have hq : (1 : ℝ) ≤ Fintype.card Fq := by exact_mod_cast Fintype.card_pos
  unfold polyOf
  rw [map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
  rw [map_mul, map_pow, norm_mul, norm_pow]
  have h1 : ‖polyToKi (Ki := Ki) (Polynomial.C (a i))‖ ≤ 1 := by
    by_cases ha : a i = 0
    · simp [ha]
    · have := CinfField.norm_const (Fq := Fq) (K := Ki) (a i) ha
      simp only [polyToKi, RingHom.coe_comp, Function.comp_apply]
      rw [show algebraMap (Polynomial Fq) (RatFunc Fq) (Polynomial.C (a i)) =
        algebraMap Fq (RatFunc Fq) (a i) from by
          rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]]
      exact this.le
  have h2 : ‖polyToKi (Ki := Ki) (Polynomial.X : Polynomial Fq)‖ = Fintype.card Fq := by
    simp only [polyToKi, RingHom.coe_comp, Function.comp_apply, RatFunc.algebraMap_X]
    exact CinfField.norm_theta (Fq := Fq) (K := Ki)
  rw [h2]
  calc ‖polyToKi (Ki := Ki) (Polynomial.C (a i))‖ * (Fintype.card Fq : ℝ) ^ (i : ℕ)
      ≤ 1 * (Fintype.card Fq : ℝ) ^ m := by
        apply mul_le_mul h1 (pow_le_pow_right₀ hq i.2.le) (by positivity) zero_le_one
    _ = _ := one_mul _

/-- **Many small periods.** -/
theorem exists_small_periods (ψ : DrinfeldData Fq Kb) (ω : Fin ψ.r → Ki)
    (hω : IsPeriodBasis ψ ω) (ε : Ki) (hε : ε ≠ 0) :
    ∃ C : ℕ, ∀ N, C ≤ N → ∃ P : Finset Ki, (∀ x ∈ P, x ∈ periodLattice ψ ∧
      ‖x‖ ≤ ‖ε‖ * (Fintype.card Fq : ℝ) ^ N) ∧
      (Fintype.card Fq : ℝ) ^ (ψ.r * N) ≤ (Fintype.card Fq : ℝ) ^ (ψ.r * C) * P.card := by
  classical
  have hq : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
  set Ω : ℝ := 1 + ∑ l, ‖ω l‖
  have hΩ : ∀ l, ‖ω l‖ ≤ Ω := fun l => by
    have := Finset.single_le_sum (f := fun l => ‖ω l‖) (fun l _ => norm_nonneg _)
      (Finset.mem_univ l)
    simp only [Ω]; linarith
  have hΩpos : 0 < Ω := by
    have := Finset.sum_nonneg (s := Finset.univ) (fun l _ => norm_nonneg (ω l)); simp only [Ω]
    linarith
  obtain ⟨C₀, hC₀⟩ := pow_unbounded_of_one_lt (Ω * (Fintype.card Fq : ℝ) / ‖ε‖) hq
  refine ⟨C₀, fun N hN => ?_⟩
  set m := N - C₀ + 1
  let F : (Fin ψ.r → Fin m → Fq) → Ki := fun a => ∑ l, polyToKi (polyOf (a l)) * ω l
  refine ⟨Finset.univ.image F, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    refine ⟨?_, ?_⟩
    · show expPsi ψ _ = 0
      rw [expPsi_eq_expVal]
      refine expVal_sum_eq_zero _ _ _ fun l _ => ?_
      have hl := hω.1 l
      change expPsi ψ (ω l) = 0 at hl
      rw [expPsi_eq_expVal] at hl
      exact expVal_poly_mul_of_zero _ _ hl
    · have hle : ‖F a‖ ≤ (Fintype.card Fq : ℝ) ^ m * Ω :=
        IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun l _ => by
          rw [norm_mul]
          exact mul_le_mul (norm_polyToKi_polyOf_le _) (hΩ l) (norm_nonneg _) (by positivity)
      refine hle.trans ?_
      have hεpos : 0 < ‖ε‖ := norm_pos_iff.2 hε
      have h1 : Ω * (Fintype.card Fq : ℝ) < ‖ε‖ * (Fintype.card Fq : ℝ) ^ C₀ := by
        rw [div_lt_iff₀ hεpos] at hC₀
        linarith
      have hm : (Fintype.card Fq : ℝ) ^ m = (Fintype.card Fq : ℝ) ^ (N - C₀) * Fintype.card Fq := by
        rw [pow_succ]
      have hN' : (Fintype.card Fq : ℝ) ^ N = (Fintype.card Fq : ℝ) ^ (N - C₀) *
          (Fintype.card Fq : ℝ) ^ C₀ := by
        rw [← pow_add, Nat.sub_add_cancel hN]
      rw [hm, hN']
      have hp : (0 : ℝ) ≤ (Fintype.card Fq : ℝ) ^ (N - C₀) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1.le hp]
  · have hinj : Function.Injective F := by
      intro a b hab
      obtain ⟨c, -, huniq⟩ := hω.2 (F a) (by
        show expPsi ψ _ = 0
        rw [expPsi_eq_expVal]
        refine expVal_sum_eq_zero _ _ _ fun l _ => ?_
        have hl := hω.1 l
        change expPsi ψ (ω l) = 0 at hl
        rw [expPsi_eq_expVal] at hl
        exact expVal_poly_mul_of_zero _ _ hl)
      have ha := huniq (fun l => polyOf (a l)) rfl
      have hb := huniq (fun l => polyOf (b l)) hab
      funext l
      exact polyOf_injective (congrFun (ha.trans hb.symm) l)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ hq.le (by
      have : ψ.r * N ≤ ψ.r * C₀ + ψ.r * (N - C₀) := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hN]
      calc ψ.r * N ≤ ψ.r * C₀ + ψ.r * (N - C₀) := this
        _ ≤ ψ.r * C₀ + m * ψ.r := by
          have : ψ.r * (N - C₀) ≤ m * ψ.r := by rw [mul_comm]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
          omega)

end Periods

section Count

variable [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb)
variable {Ki : Type*} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

/-- `f_b(e_{G'}(u)) = e_ψ(ι(b) u)` for a row `b` of endomorphisms of block `λ`. -/
theorem rowPoly_expPt (hG : IsNormalized G) (lam : Fin G.cd.ℓ) (b : G.Idx lam → Kb)
    (hb : ∀ j, b j ∈ endDiffs (G.cd.ψ lam)) (u : Fin G.n → Ki) :
    MvPolynomial.eval₂ (algebraMap Kb Ki) (G.expPt Ki u) (rowPolyB G G.cd.cls b) =
      ((G.cd.ψ lam).mapAlgHom (IsScalarTower.toAlgHom (RatFunc Fq) Kb Ki)).expVal
        (∑ j, algebraMap Kb Ki (b j) * u j.1) := by
  rw [← MvPolynomial.aeval_def,
    Sec5.TwoIneqB.algHom_rowPolyB G G.cd.cls b hb, expVal_sum']
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨hmor, h0⟩ := PolarScaling.endoOf_spec' G lam (hb j)
  rw [MvPolynomial.aeval_X]
  have hφj : G.φ j.1 = G.cd.ψ lam := (hG.2 j.1).trans (congrArg _ j.2)
  have he : G.expPt Ki u j.1 =
      ((G.cd.ψ lam).mapAlgHom (IsScalarTower.toAlgHom (RatFunc Fq) Kb Ki)).expVal (u j.1) := by
    have := expPt_eq_expVal G (Ki := Ki) j.1 (u j.1)
    rw [hφj] at this
    exact this
  rw [he, ← expVal_endo hmor, h0]

/-- **Step 3 of `prop:pos`** (the period count), with `h_k(w) = ∑_j ι(m_{N,k,j}) L_j(w)`. -/
theorem count_step_proof (hG : IsNormalized G) (X : Set (Fin G.n → Kb)) (d : ℕ)
    (L : Fin G.n → MvPowerSeries (Fin d) Ki) (hL : LogChart G Ki X d L)
    {ι : Type} [Fintype ι] (blk : ι → Fin G.cd.ℓ) (z₀ : Fin d → Ki)
    (m : ℕ → ∀ k, G.Idx (blk k) → Kb) (hmB : ∀ N k i, m N k i ∈ endDiffs (G.cd.ψ (blk k)))
    (ε : Ki) (hε : ε ≠ 0) (N₀ : ℕ)
    (hsurj : ∀ N, N₀ ≤ N → ∀ t : ι → Ki, (∀ k, ‖t k‖ ≤ 1) →
      ∃ w ∈ unitBall Ki d, ∀ k,
        (∑ j, algebraMap Kb Ki (m N k j) * evalPS (L j.1) w) -
          ∑ j, algebraMap Kb Ki (m N k j) * evalPS (L j.1) z₀ = theta Fq Ki ^ N * ε * t k) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₁ : ℕ, ∀ N, N₁ ≤ N → ∃ ξ₀ : ι → Ki, ∃ r : ℝ, 0 < r ∧
      ∀ ξ : ι → Ki, (∀ k, ‖ξ k - ξ₀ k‖ ≤ r) →
        ∃ S : Finset (Fin G.n → Ki), (∀ x ∈ S, x ∈ ptsOver Ki X ∧
          ∀ k, MvPolynomial.eval₂ (algebraMap Kb Ki) x (rowPolyB G G.cd.cls (m N k)) = ξ k) ∧
          c * (Fintype.card Fq : ℝ) ^ (N * ∑ k, (G.cd.ψ (blk k)).r) ≤ S.card := by
  classical
  have hq1 : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
  have hq0 : (0 : ℝ) < Fintype.card Fq := by linarith
  set φ : ι → DrinfeldData Fq Ki := fun k =>
    (G.cd.ψ (blk k)).mapAlgHom (IsScalarTower.toAlgHom (RatFunc Fq) Kb Ki) with hφ
  choose ω hω using fun k => exists_periodBasis (Ki := Ki) (G.cd.ψ (blk k)) (G.cd.ψ_s (blk k))
  choose C hC using fun k => exists_small_periods (G.cd.ψ (blk k)) (ω k) (hω k) ε hε
  choose ρ hρ hinjρ hmapsρ hlog using fun k => KinfPeriods.exists_local_inverse (φ k)
  set ρ₀ : ℝ := 1 / (1 + ∑ k, 1 / ρ k) with hρ₀
  have hsum0 : 0 ≤ ∑ k, 1 / ρ k := Finset.sum_nonneg fun k _ => (one_div_pos.2 (hρ k)).le
  have hρ₀pos : 0 < ρ₀ := by positivity
  have hρ₀le : ∀ k, ρ₀ ≤ ρ k := fun k => by
    have h1 : 1 / ρ k ≤ 1 + ∑ k, 1 / ρ k := by
      have := Finset.single_le_sum (f := fun k => 1 / ρ k)
        (fun k _ => (one_div_pos.2 (hρ k)).le) (Finset.mem_univ k)
      linarith
    rw [hρ₀, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (hρ k)] at h1
    linarith
  set R : ℝ := 1 + ∑ k, ρ k with hR
  have hRρ : ∀ k, ρ k ≤ R := fun k => by
    have := Finset.single_le_sum (f := ρ) (fun k _ => (hρ k).le) (Finset.mem_univ k)
    linarith
  have hεpos : 0 < ‖ε‖ := norm_pos_iff.2 hε
  obtain ⟨Nε, hNε⟩ := pow_unbounded_of_one_lt (R / ‖ε‖) hq1
  have hRε : ∀ N, Nε ≤ N → R ≤ ‖ε‖ * (Fintype.card Fq : ℝ) ^ N := fun N hN => by
    have h1 : R < ‖ε‖ * (Fintype.card Fq : ℝ) ^ Nε := by
      rw [div_lt_iff₀ hεpos] at hNε; linarith
    have h2 := pow_le_pow_right₀ hq1.le hN
    nlinarith
  set c : ℝ := 1 / ∏ k, (Fintype.card Fq : ℝ) ^ ((G.cd.ψ (blk k)).r * C k) with hc
  have hcpos : 0 < c := by positivity
  refine ⟨c, hcpos, max N₀ (max Nε (∑ k, C k)), fun N hN => ?_⟩
  have hN₀ : N₀ ≤ N := le_of_max_le_left hN
  have hNε' : Nε ≤ N := le_trans (le_max_left _ _) (le_of_max_le_right hN)
  have hNC : ∀ k, C k ≤ N := fun k => le_trans
    (Finset.single_le_sum (f := C) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
    (le_trans (le_max_right _ _) (le_of_max_le_right hN))
  set h : ι → (Fin d → Ki) → Ki := fun k w => ∑ j, algebraMap Kb Ki (m N k j) * evalPS (L j.1) w
  refine ⟨fun k => (φ k).expVal (h k z₀), ρ₀, hρ₀pos, fun ξ hξ => ?_⟩
  -- local logarithms
  have hv : ∀ k, ∃ v : Ki, ‖v‖ ≤ ρ k ∧ (φ k).expVal v = ξ k - (φ k).expVal (h k z₀) := by
    intro k
    obtain ⟨x, -, hx, hxe⟩ := hlog k ⊤ (by simp) (fun _ => trivial) _ trivial
      ((hξ k).trans (hρ₀le k))
    exact ⟨x, hx, hxe⟩
  choose v hvle hve using hv
  -- small periods
  choose P hPmem hPcard using fun k => hC k N (hNC k)
  set T := Fintype.piFinset P
  have hθ : theta Fq Ki ^ N * ε ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ fun h0 => ?_) hε
    have := CinfField.norm_theta (Fq := Fq) (K := Ki)
    rw [h0, norm_zero] at this; linarith
  have hθn : ‖theta Fq Ki ^ N * ε‖ = (Fintype.card Fq : ℝ) ^ N * ‖ε‖ := by
    rw [norm_mul, norm_pow, CinfField.norm_theta (Fq := Fq) (K := Ki)]
  set t : (ι → Ki) → ι → Ki := fun a k => (theta Fq Ki ^ N * ε)⁻¹ * (v k + a k)
  have ht : ∀ a ∈ T, ∀ k, ‖t a k‖ ≤ 1 := by
    intro a ha k
    have hak := (hPmem k (a k) (Fintype.mem_piFinset.1 ha k)).2
    have hvk : ‖v k‖ ≤ ‖ε‖ * (Fintype.card Fq : ℝ) ^ N :=
      ((hvle k).trans (hRρ k)).trans (hRε N hNε')
    have hsum : ‖v k + a k‖ ≤ ‖ε‖ * (Fintype.card Fq : ℝ) ^ N :=
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hvk hak)
    simp only [t]
    rw [norm_mul, norm_inv, hθn]
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  have hw : ∀ a : ι → Ki, ∃ w ∈ unitBall Ki d,
      a ∈ T → ∀ k, h k w - h k z₀ = theta Fq Ki ^ N * ε * t a k := by
    intro a
    by_cases ha : a ∈ T
    · obtain ⟨w, hw, hwe⟩ := hsurj N hN₀ (t a) (ht a ha)
      exact ⟨w, hw, fun _ => hwe⟩
    · exact ⟨fun _ => 0, fun _ => by simp, fun h' => absurd h' ha⟩
  choose w hwball hweq using hw
  have hweq' : ∀ a ∈ T, ∀ k, h k (w a) = h k z₀ + (v k + a k) := by
    intro a ha k
    have := hweq a ha k
    simp only [t] at this
    rw [← mul_assoc, mul_inv_cancel₀ hθ, one_mul] at this
    linear_combination this
  set xOf : (Fin d → Ki) → Fin G.n → Ki := fun z => G.expPt Ki (fun i => evalPS (L i) z)
  refine ⟨T.image fun a => xOf (w a), ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    refine ⟨hL.2.1 _ (hwball a), fun k => ?_⟩
    rw [rowPoly_expPt G hG (blk k) (m N k) (hmB N k) _]
    change (φ k).expVal (h k (w a)) = ξ k
    have hak := (hPmem k (a k) (Fintype.mem_piFinset.1 ha k)).1
    change expPsi _ (a k) = 0 at hak
    rw [expPsi_eq_expVal] at hak
    rw [hweq' a ha k, expVal_add', expVal_add', hve k, hak]
    ring
  · have hinj : Set.InjOn (fun a => xOf (w a)) T := by
      intro a ha a' ha' heq
      have hww : w a = w a' := hL.2.2.1 (hwball a) (hwball a') heq
      funext k
      have h1 := hweq' a ha k
      have h2 := hweq' a' ha' k
      rw [hww] at h1
      linear_combination h2 - h1
    rw [Finset.card_image_of_injOn hinj, Fintype.card_piFinset]
    push_cast
    have hprod : (Fintype.card Fq : ℝ) ^ (N * ∑ k, (G.cd.ψ (blk k)).r) =
        ∏ k, (Fintype.card Fq : ℝ) ^ ((G.cd.ψ (blk k)).r * N) := by
      rw [Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun k _ => by rw [mul_comm]
    rw [hprod, hc, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity), ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun k _ => by positivity) fun k _ => by
      rw [mul_comm (P k).card.cast]
      first
        | exact hPcard k
        | (rw [mul_comm N]; exact hPcard k)

end Count

end

end ZilberPinkCurves.PosCount
