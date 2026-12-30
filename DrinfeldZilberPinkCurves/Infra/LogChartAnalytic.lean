module

public import DrinfeldZilberPinkCurves.Infra.LogChartAlg
public import DrinfeldZilberPinkLowDim.Infra.ConvSubst
public import DrinfeldZilberPinkLowDim.Infra.ConvLocal
public import DrinfeldZilberPinkLowDim.Infra.RigidBaseChange
public import DrinfeldZilberPinkLowDim.Proofs.SmallLog
public import DrinfeldZilberPinkCurves.Infra.LogChartHelpers
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.Supporting
public import DrinfeldZilberPinkLowDim.Unified.Consequences.Intersections

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Analytic half of `exists_logChart`

* `exists_anParam`: an analytic parametrization `z ↦ x(z)` of `X(C_∞)` near a point, by convergent
  series in `d` variables, with `x_{ι k}(z) = y₀_k + z_k`. From the hypersurface model
  `exists_algParam`: `t(z)` solves `P(y₀ + z, t) = 0` by the analytic inverse function theorem
  (`Rigid.exists_inverse`), and `x = R(y₀ + z, t(z)) / D(y₀ + z)`.
* `exists_logSeries`: a convergent inverse `Λ` of `e_G` near `0` (`Rigid.exists_inverse` for the
  diagonal map `u ↦ (e_{φ_i}(u_i))_i`, whose linear part is the identity).
-/

universe u v w

namespace ZilberPinkCurves.LogChart

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPinkLowDim MvPowerSeries

noncomputable section

/-- **Analytic parametrization of `X(C_∞)`** (TRUE: analytic implicit function theorem applied to
the hypersurface model). -/
theorem exists_anParam {Kb : Type v} [Field Kb] [IsAlgClosed Kb] {Ki : Type u} [NormedField Ki]
    [IsUltrametricDist Ki] [CompleteSpace Ki] [IsAlgClosed Ki] [Algebra Kb Ki] {N : ℕ}
    (V : Set (Fin N → Kb)) (hV : WeakZilberPink.IsIrred V) (d : ℕ)
    (hd : ZilberPinkLowDim.Sec5.vdim V = d) :
    ∃ (ι : Fin d → Fin N) (x : Fin N → MvPowerSeries (Fin d) Ki) (y₀ : Fin d → Ki) (ρ : ℝ),
      0 < ρ ∧ (∀ i, IsRestricted (fun _ => ρ) (x i)) ∧
      (∀ k, x (ι k) = C (y₀ k) + X k) ∧
      ∀ z : Fin d → Ki, (∀ k, ‖z k‖ ≤ ρ) →
        (fun i => evalPS (x i) z) ∈ ZilberPinkCurves.ptsOver Ki V := by
  classical
  obtain ⟨ι, P, D, R, y₀, t₀, hRι, hP0, hPd, hD0, hsub⟩ := exists_algParam.{u, v} V hV d hd
  set a0 : Option (Fin d) → Kb := fun o => Option.elim o t₀ y₀ with ha0
  let e : Option (Fin d) → Fin (d + 1) := fun o => Option.elim o (Fin.last d) Fin.castSucc
  have he : Function.Injective e := by
    rintro (_ | k) (_ | k') h
    · rfl
    · exact absurd h.symm (Fin.castSucc_ne_last k')
    · exact absurd h (Fin.castSucc_ne_last k)
    · exact congrArg some (Fin.castSucc_injective _ h)
  let T : Option (Fin d) → MvPowerSeries (Fin (d + 1)) Ki :=
    fun o => C (algebraMap Kb Ki (a0 o)) + X (e o)
  let F : MvPowerSeries (Fin (d + 1)) Ki := MvPolynomial.aeval T P
  have hCconv : ∀ {τ : Type} (x : Ki), (C x : MvPowerSeries τ Ki) ∈ Rigid.convPS Ki τ := by
    intro τ x
    have h := Rigid.coe_mem_convPS (K := Ki) (MvPolynomial.C (σ := τ) x)
    rwa [MvPolynomial.coe_C] at h
  have hTconv : ∀ o, T o ∈ Rigid.convPS Ki (Fin (d + 1)) := fun o =>
    Subring.add_mem _ (hCconv _) (Rigid.X_mem_convPS _)
  have hFconv : F ∈ Rigid.convPS Ki (Fin (d + 1)) := aeval_mem_convPS T hTconv P
  set c : Ki := algebraMap Kb Ki (MvPolynomial.eval a0 (MvPolynomial.pderiv none P)) with hcdef
  have hc : c ≠ 0 := by
    rw [hcdef]; exact (map_ne_zero _).mpr hPd
  obtain ⟨hF0, hF1⟩ := coeff_aeval_translate (Ki := Ki) P a0 e he none
  have hF0' : constantCoeff F = 0 := by
    show constantCoeff (MvPolynomial.aeval T P) = 0
    rw [hF0, show MvPolynomial.eval a0 P = 0 from hP0, map_zero]
  have hF1' : coeff (Finsupp.single (Fin.last d) 1) F = c := hF1
  have hCF : C c⁻¹ * F ∈ Rigid.convPS Ki (Fin (d + 1)) :=
    Subring.mul_mem _ (hCconv _) hFconv
  let φ : Fin (d + 1) → Rigid.convPS Ki (Fin (d + 1)) := fun j =>
    if j = Fin.last d then ⟨C c⁻¹ * F, hCF⟩ else ⟨X j, Rigid.X_mem_convPS j⟩
  have h0 : ∀ j, constantCoeff (φ j : MvPowerSeries (Fin (d + 1)) Ki) = 0 := by
    intro j
    by_cases hj : j = Fin.last d
    · simp only [φ, if_pos hj]; simp [hF0']
    · simp only [φ, if_neg hj]; simp
  let A : Matrix (Fin (d + 1)) (Fin (d + 1)) Ki := fun i j =>
    coeff (Finsupp.single j 1) (φ i : MvPowerSeries (Fin (d + 1)) Ki)
  have hA : IsUnit A.det := by
    have hlow : A.IsLowerTriangular := by
      intro i j hij
      have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
      have hi : i ≠ Fin.last d := fun h => by
        rw [h] at hij'; exact absurd hij' (not_lt.mpr (Fin.le_last j))
      simp only [A, φ, if_neg hi, coeff_X]
      rw [if_neg]
      intro h
      exact hij'.ne' (Finsupp.single_left_injective one_ne_zero h)
    rw [Matrix.det_of_isLowerTriangular A hlow]
    have hdiag : ∀ i, A i i = 1 := by
      intro i
      by_cases hi : i = Fin.last d
      · simp only [A, φ, if_pos hi]
        rw [hi, coeff_C_mul, hF1', inv_mul_cancel₀ hc]
      · simp only [A, φ, if_neg hi, coeff_X, if_true]
    simp [hdiag]
  obtain ⟨ψ, hψ0, -, hψ⟩ := Rigid.exists_right_inverse φ h0 A hA (fun i j => rfl)
  set ψ' : Fin (d + 1) → MvPowerSeries (Fin (d + 1)) Ki := fun j => ψ j with hψ'
  have hsψ : HasSubst ψ' := hasSubst_of_constantCoeff_zero hψ0
  have hψy : ∀ k, ψ' (Fin.castSucc k) = X (Fin.castSucc k) := by
    intro k
    have h := hψ (Fin.castSucc k)
    simp only [φ, if_neg (Fin.castSucc_ne_last k)] at h
    rwa [subst_X hsψ] at h
  have hCsubst : ∀ {τ : Type} (b : Fin (d + 1) → MvPowerSeries τ Ki) (hb : HasSubst b) (x : Ki),
      subst b (C x : MvPowerSeries (Fin (d + 1)) Ki) = C x := fun b hb x => by
    have := (substAlgHom (R := Ki) hb).commutes x
    simpa [MvPowerSeries.algebraMap_apply] using this
  have hψt : subst ψ' F = C c * X (Fin.last d) := by
    have h := hψ (Fin.last d)
    simp only [φ, if_pos rfl] at h
    rw [← coe_substAlgHom hsψ, map_mul, coe_substAlgHom hsψ, hCsubst ψ' hsψ] at h
    rw [← h, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  -- kill the last variable
  let κ : Fin (d + 1) → MvPowerSeries (Fin d) Ki := Fin.lastCases 0 (fun k => X k)
  have hκl : κ (Fin.last d) = 0 := Fin.lastCases_last
  have hκc : ∀ k, κ (Fin.castSucc k) = X k := fun k => Fin.lastCases_castSucc k
  have hκ0 : ∀ j, constantCoeff (κ j) = 0 := by
    intro j
    induction j using Fin.lastCases with
    | last => rw [hκl, map_zero]
    | cast k => rw [hκc]; simp
  have hsκ : HasSubst κ := hasSubst_of_constantCoeff_zero hκ0
  have hκconv : ∀ j, κ j ∈ Rigid.convPS Ki (Fin d) := by
    intro j
    induction j using Fin.lastCases with
    | last => rw [hκl]; exact Subring.zero_mem _
    | cast k => rw [hκc]; exact Rigid.X_mem_convPS k
  set τ : MvPowerSeries (Fin d) Ki := subst κ (ψ' (Fin.last d)) with hτdef
  have hτconv : τ ∈ Rigid.convPS Ki (Fin d) :=
    Rigid.subst_mem_convPS (ψ (Fin.last d)) (fun j => ⟨κ j, hκconv j⟩) hκ0
  have hτ0 : constantCoeff τ = 0 := constantCoeff_subst_eq_zero hsκ hκ0 (hψ0 _)
  set yS : Fin d → MvPowerSeries (Fin d) Ki := fun k => C (algebraMap Kb Ki (y₀ k)) + X k
    with hyS
  set tS : MvPowerSeries (Fin d) Ki := C (algebraMap Kb Ki t₀) + τ with htS
  set Tt : Option (Fin d) → MvPowerSeries (Fin d) Ki := fun o => Option.elim o tS yS with hTt
  have hsubF : ∀ (b : Fin (d + 1) → MvPowerSeries (Fin d) Ki) (hb : HasSubst b),
      subst b F = MvPolynomial.aeval (fun o => C (algebraMap Kb Ki (a0 o)) + b (e o)) P := by
    intro b hb
    have h := MvPolynomial.comp_aeval_apply (R := Kb) (f := T)
      ((substAlgHom (R := Ki) hb).restrictScalars Kb) P
    simp only [AlgHom.coe_restrictScalars', coe_substAlgHom] at h
    rw [h]
    congr 2
    funext o
    simp only [T]
    rw [← coe_substAlgHom hb, map_add, coe_substAlgHom hb, hCsubst b hb, subst_X hb]
  have hsκψ : HasSubst (fun j => subst κ (ψ' j)) :=
    hasSubst_of_constantCoeff_zero fun j => constantCoeff_subst_eq_zero hsκ hκ0 (hψ0 j)
  have hPS : MvPolynomial.aeval Tt P = 0 := by
    have h := congrArg (subst κ) hψt
    rw [subst_comp_subst_apply hsψ hsκ, hsubF _ hsκψ, ← coe_substAlgHom hsκ, map_mul,
      coe_substAlgHom hsκ, hCsubst κ hsκ, subst_X hsκ, hκl, mul_zero] at h
    rw [← h]
    congr 2
    funext o
    cases o with
    | none => rfl
    | some k =>
      simp only [hTt, hyS, Option.elim, e, a0]
      rw [hψy, subst_X hsκ, hκc]
  have hcc : ∀ p : MvPolynomial (Option (Fin d)) Kb,
      constantCoeff (MvPolynomial.aeval Tt p) = algebraMap Kb Ki (MvPolynomial.eval a0 p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C x => simp [MvPowerSeries.algebraMap_apply]
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
    | mul_X p o hp =>
      rw [map_mul, MvPolynomial.aeval_X, map_mul, hp, MvPolynomial.eval_mul, MvPolynomial.eval_X,
        map_mul]
      congr 1
      cases o with
      | none => simp [hTt, htS, hτ0, a0]
      | some k => simp [hTt, hyS, a0]
  set DS := MvPolynomial.aeval Tt D with hDS
  have hTtconv : ∀ o, Tt o ∈ Rigid.convPS Ki (Fin d) := by
    intro o
    cases o with
    | none => exact Subring.add_mem _ (hCconv _) hτconv
    | some k => exact Subring.add_mem _ (hCconv _) (Rigid.X_mem_convPS k)
  have hDSconv : DS ∈ Rigid.convPS Ki (Fin d) := aeval_mem_convPS Tt hTtconv D
  have hDS0 : constantCoeff DS ≠ 0 := by
    rw [hDS, hcc]; exact (map_ne_zero _).mpr hD0
  obtain ⟨U, hU⟩ := Rigid.convPS_isUnit_of_constantCoeff_ne_zero ⟨DS, hDSconv⟩ hDS0
  set w : MvPowerSeries (Fin d) Ki := (((U⁻¹ : (Rigid.convPS Ki (Fin d))ˣ) :
    Rigid.convPS Ki (Fin d)) : MvPowerSeries (Fin d) Ki) with hw
  have hwconv : w ∈ Rigid.convPS Ki (Fin d) := Subtype.property _
  have hDw : DS * w = 1 := by
    have h := congrArg (fun u : Rigid.convPS Ki (Fin d) => (u : MvPowerSeries (Fin d) Ki))
      U.mul_inv
    simp only [hU, Subring.coe_mul, Subring.coe_one] at h
    exact h
  -- algebraic independence of `y₀ + z`
  have hind : ∀ c : MvPolynomial (Fin d) Kb, c ≠ 0 → MvPolynomial.aeval yS c ≠ 0 := by
    intro c hc0 h
    set q : MvPolynomial (Fin d) Ki := MvPolynomial.aeval (fun k =>
      MvPolynomial.C (algebraMap Kb Ki (y₀ k)) + MvPolynomial.X k) c with hq
    have hcoeAll : ∀ c' : MvPolynomial (Fin d) Kb, ((MvPolynomial.aeval (fun k =>
        MvPolynomial.C (algebraMap Kb Ki (y₀ k)) + MvPolynomial.X k) c' : MvPolynomial (Fin d) Ki) :
        MvPowerSeries (Fin d) Ki) = MvPolynomial.aeval yS c' := by
      intro c'
      induction c' using MvPolynomial.induction_on with
      | C x => simp [MvPowerSeries.algebraMap_apply, MvPolynomial.algebraMap_eq]
      | add p q hp hq => rw [map_add, map_add, MvPolynomial.coe_add, hp, hq]
      | mul_X p k hp =>
        rw [map_mul, map_mul, MvPolynomial.coe_mul, hp, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
          MvPolynomial.coe_add, MvPolynomial.coe_C, MvPolynomial.coe_X]
    have hq0 : q = 0 := by
      have hcoe := hcoeAll c
      rw [← hq, h] at hcoe
      exact_mod_cast hcoe
    have hcomp := MvPolynomial.comp_aeval_apply (R := Kb) (f := fun k =>
        MvPolynomial.C (algebraMap Kb Ki (y₀ k)) + MvPolynomial.X (R := Ki) k)
      ((MvPolynomial.aeval (R := Ki) (fun k =>
        MvPolynomial.X k - MvPolynomial.C (algebraMap Kb Ki (y₀ k)))).restrictScalars Kb) c
    simp only [AlgHom.coe_restrictScalars', map_add, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      MvPolynomial.algebraMap_eq, add_sub_cancel] at hcomp
    rw [← hq, hq0, map_zero, ← MvPolynomial.aeval_map_algebraMap Ki,
      MvPolynomial.aeval_X_left_apply] at hcomp
    exact hc0 (MvPolynomial.map_injective _ (algebraMap Kb Ki).injective
      (by rw [← hcomp, map_zero]))
  have hvan := hsub (MvPowerSeries (Fin d) Ki) yS tS w hind hPS hDw
  obtain ⟨x, hx⟩ : ∃ x : Fin N → MvPowerSeries (Fin d) Ki,
      ∀ j, x j = MvPolynomial.aeval Tt (R j) * w := ⟨_, fun _ => rfl⟩
  have hvan' : ∀ f ∈ MvPolynomial.vanishingIdeal Kb V, MvPolynomial.aeval x f = 0 := by
    intro f hf
    have h := hvan f hf
    have hxe : x = fun j => MvPolynomial.aeval (fun o => Option.elim o tS yS) (R j) * w :=
      funext hx
    rw [hxe]; exact h
  have hxconv : ∀ j, x j ∈ Rigid.convPS Ki (Fin d) := fun j => by
    rw [hx]; exact Subring.mul_mem _ (aeval_mem_convPS Tt hTtconv _) hwconv
  obtain ⟨ρ, hρ, hxρ⟩ :=
    Rigid.exists_common_radius (fun j => (⟨x j, hxconv j⟩ : Rigid.convPS Ki (Fin d)))
  refine ⟨ι, x, fun k => algebraMap Kb Ki (y₀ k), ρ, hρ, hxρ, fun k => ?_, fun z hz => ?_⟩
  · rw [hx, hRι, map_mul, MvPolynomial.aeval_X, mul_assoc, ← hDS, hDw, mul_one]
    rfl
  · show _ ∈ Rigid.baseExt V
    rw [RigidBaseChange.mem_baseExt_iff]
    intro f hf
    rw [← (evalPS_aeval x hxρ z hz f).2, hvan' f hf, Rigid.evalPS_zero_series]

/-- `e_{φ_i}` evaluated as a power series is `e_G` (adapted from
`ZilberPinkLowDim.Sec7FibreCard.evalPS_addX`). -/
theorem evalPS_expSeries {Fq : Type w} [Field Fq] [Fintype Fq] {Kb : Type v} [Field Kb]
    [Algebra (RatFunc Fq) Kb] (G : ProdModule Fq Kb) {Ki : Type u} [NormedField Ki]
    [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki] [Algebra Kb Ki] (i : Fin G.n)
    (u : Fin G.n → Ki) : evalPS (G.expSeries Ki i) u = G.expPt Ki u i := by
  classical
  have hQ : 2 ≤ (G.φ i).Q0 := DenisAxSchanuel.two_le_Q0 _
  unfold evalPS
  have hinj : Function.Injective fun m : ℕ => Finsupp.single i ((G.φ i).Q0 ^ m) := fun m m' h =>
    Nat.pow_right_injective hQ (Finsupp.single_injective i h)
  rw [← hinj.tsum_eq (f := fun e : Fin G.n →₀ ℕ =>
    MvPowerSeries.coeff e (G.expSeries Ki i) * e.prod fun i j => u i ^ j)]
  · refine tsum_congr fun m => ?_
    simp only [ProdModule.expSeries]
    rw [coeff_addX_single _ hQ, Finsupp.prod_single_index (by simp)]
  · intro e he
    by_contra h
    apply he
    show MvPowerSeries.coeff e (G.expSeries Ki i) * _ = 0
    simp only [ProdModule.expSeries]
    rw [coeff_addX_of_not _ _ i e (fun ⟨m, hm⟩ => h ⟨m, hm.symm⟩), zero_mul]

/-- **A convergent logarithm of `e_G` near `0`** (TRUE: inverse function theorem). -/
theorem exists_logSeries {Fq : Type w} [Field Fq] [Fintype Fq] {Kb : Type v} [Field Kb]
    [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (G : ProdModule Fq Kb) {Ki : Type u} [NormedField Ki] [IsUltrametricDist Ki]
    [Algebra (RatFunc Fq) Ki] [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki] :
    ∃ (Λ : Fin G.n → MvPowerSeries (Fin G.n) Ki) (r : ℝ), 0 < r ∧
      (∀ i, IsRestricted (fun _ => r) (Λ i)) ∧ (∀ i, constantCoeff (Λ i) = 0) ∧
      (∀ i j, coeff (Finsupp.single j 1) (Λ i) = if i = j then 1 else 0) ∧
      ∀ s : Fin G.n → Ki, (∀ j, ‖s j‖ ≤ r) → G.expPt Ki (fun i => evalPS (Λ i) s) = s := by
  classical
  have : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  have hQ : ∀ i, 2 ≤ (G.φ i).Q0 := fun i => DenisAxSchanuel.two_le_Q0 _
  have hent : ∀ i, IsRestricted (fun _ => (1 : ℝ)) (G.expSeries Ki i) := fun i =>
    Supporting.isRestricted_expSeries G i _
  let φ : Fin G.n → Rigid.convPS Ki (Fin G.n) := fun i => ⟨G.expSeries Ki i, 1, one_pos, hent i⟩
  have h0 : ∀ i, constantCoeff (φ i : MvPowerSeries (Fin G.n) Ki) = 0 := by
    intro i
    show constantCoeff (G.expSeries Ki i) = 0
    rw [← coeff_zero_eq_constantCoeff_apply, ProdModule.expSeries, coeff_addX_of_not]
    rintro ⟨k, hk⟩
    have := congrArg (fun t => t i) hk
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_eq_same] at this
    exact absurd this (pow_pos (by have := hQ i; omega) k).ne
  have hlin : ∀ i j, coeff (Finsupp.single j 1) (φ i : MvPowerSeries (Fin G.n) Ki) =
      (1 : Matrix (Fin G.n) (Fin G.n) Ki) i j := by
    intro i j
    show coeff (Finsupp.single j 1) (G.expSeries Ki i) = _
    by_cases hij : i = j
    · subst hij
      rw [show Finsupp.single i 1 = Finsupp.single i ((G.φ i).Q0 ^ 0) by simp,
        ProdModule.expSeries, coeff_addX_single _ (hQ i), Matrix.one_apply_eq]
      simp [ProdModule.expCoeffC, expCoeff_zero]
    · rw [ProdModule.expSeries, coeff_addX_of_not, Matrix.one_apply_ne hij]
      rintro ⟨k, hk⟩
      have := congrArg (fun t => t j) hk
      simp [hij] at this
  obtain ⟨ψ, hψ0, hψlin, hψ⟩ := Rigid.exists_right_inverse φ h0 1 (by simp) hlin
  obtain ⟨r₀, hr₀, hψr⟩ := Rigid.exists_common_radius ψ
  have hev := fun i => Rigid.evalPS_subst one_pos hr₀ (G.expSeries Ki i) (hent i)
    (fun j => (ψ j : MvPowerSeries (Fin G.n) Ki)) hψ0 hψr
  choose s hs hev using hev
  obtain ⟨r, hr, hrr₀, hrs⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ r₀ ∧ ∀ i, r ≤ s i := by
    rcases isEmpty_or_nonempty (Fin G.n) with h | h
    · exact ⟨r₀, hr₀, le_rfl, fun i => h.elim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min s
      exact ⟨min r₀ (s i₀), lt_min hr₀ (hs i₀), min_le_left _ _,
        fun i => (min_le_right _ _).trans (hi₀ i)⟩
  refine ⟨fun i => ψ i, r, hr, fun i => TauCeti.MvPowerSeries.isRestricted_of_le (hψr i)
    (fun _ => hr.le) (fun _ => hrr₀), hψ0, fun i j => ?_, fun v hv => ?_⟩
  · rw [hψlin, inv_one, Matrix.one_apply]
  · funext i
    have h := (hev i v (fun j => (hv j).trans (hrs i))).2
    have hX := hψ i
    simp only [φ] at hX
    rw [hX, ← MvPolynomial.coe_X, Rigid.evalPS_coe_poly', MvPolynomial.eval_X,
      evalPS_expSeries] at h
    exact h.symm

end

end ZilberPinkCurves.LogChart
