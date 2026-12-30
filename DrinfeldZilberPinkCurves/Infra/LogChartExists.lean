module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkCurves.Infra.LogChartAnalytic
public import DrinfeldZilberPinkCurves.Infra.LogChartHelpers
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.AL

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Existence of an analytic chart with a logarithm (`LogChart`) at a smooth point

Shared by leaves D-DIFFPOS (`lem:diffpos`) and P-POSALL (`cor:posall`). Proved (LOGCHART,
krasner-opus). Route (deviation M61): no smooth point is used.
* `LogChart.exists_algParam` (`Infra/LogChartAlg.lean`): coordinates `y = x_ι` forming a separating
  transcendence basis of `k̄(X)` (`Infra/LogChartSep.lean`), a primitive element `θ` with minimal
  polynomial `P(y, t)`, `x = R(y, θ) / D(y)`, a point `(y₀, t₀)` of `X` with `P = 0`, `∂_t P ≠ 0`,
  `D ≠ 0`, and the substitution property in any domain.
* `LogChart.exists_anParam` (`Infra/LogChartAnalytic.lean`): `t(z)` with `P(y₀ + z, t(z)) = 0` by
  `Rigid.exists_right_inverse`, so `x(z) = R / D` is a convergent parametrization of `X(C_∞)` with
  `x_{ι k}(z) = y₀_k + z_k`.
* `LogChart.exists_logSeries`: a convergent inverse `Λ` of `e_G` near `0`.
* Here: `L(w) = u₀ + Λ(x(εw) - x₀)` with `e_G(u₀) = x₀` (`smalllog_exists_proof`), rescaled by a
  small `ε = θ^{-m}`; injectivity from the coordinates `ι`, rank `d` from the chain rule.
-/

universe u v w

namespace ZilberPinkCurves

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5

noncomputable section

/-- Elements of small positive norm (`θ^{-m}`). -/
theorem LogChart.exists_small {Fq : Type w} [Field Fq] [Fintype Fq] {Ki : Type u} [NormedField Ki]
    [Algebra (RatFunc Fq) Ki] [CinfField Fq Ki] {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : Ki, ε ≠ 0 ∧ ‖ε‖ ≤ δ := by
  have hq : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
  have hθ : ‖theta Fq Ki‖ = Fintype.card Fq := CinfField.norm_theta
  have hθ0 : theta Fq Ki ≠ 0 := by
    intro h; rw [h, norm_zero] at hθ; linarith
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ (inv_lt_one_of_one_lt₀ hq)
  refine ⟨(theta Fq Ki)⁻¹ ^ m, pow_ne_zero _ (inv_ne_zero hθ0), ?_⟩
  rw [norm_pow, norm_inv, hθ]
  exact hm.le

theorem exists_logChart {Fq : Type w} [Field Fq] [Fintype Fq] {Kb : Type v} [Field Kb]
    [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (G : ProdModule Fq Kb) {Ki : Type u} [NormedField Ki] [IsUltrametricDist Ki]
    [Algebra (RatFunc Fq) Ki] [CinfField Fq Ki] [Algebra Kb Ki]
    [IsScalarTower (RatFunc Fq) Kb Ki] (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (X : Set (Fin G.n → Kb)) (hX : IsIrred X) (d : ℕ) (hd : vdim X = d) (hd1 : 1 ≤ d) :
    ∃ L : Fin G.n → MvPowerSeries (Fin d) Ki, LogChart G Ki X d L := by
  have : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  have : IsAlgClosed Ki := CinfField.algClosed (Fq := Fq)
  obtain ⟨ι, x, y₀, ρ, hρ, hxρ, hxι, hxV⟩ := LogChart.exists_anParam (Ki := Ki) X hX d hd
  obtain ⟨Λ, r, hr, hΛr, hΛ0, hΛlin, hΛe⟩ := LogChart.exists_logSeries G (Ki := Ki)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin G.n → Ki, ∀ i, x₀ i = MvPowerSeries.constantCoeff (x i) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : Fin G.n → MvPowerSeries (Fin d) Ki,
      ∀ i, a i = x i - MvPowerSeries.C (x₀ i) := ⟨_, fun _ => rfl⟩
  have ha0 : ∀ i, MvPowerSeries.constantCoeff (a i) = 0 := fun i => by
    simp [ha, hx₀]
  have har : ∀ i, MvPowerSeries.IsRestricted (fun _ => ρ) (a i) := fun i => by
    rw [ha]; exact (hxρ i).sub (MvPowerSeries.isRestricted_C _ _)
  have hsev := fun i => Rigid.evalPS_subst hr hρ (Λ i) (hΛr i) a ha0 har
  choose s hs hsev using hsev
  obtain ⟨s₀, hs₀, hs₀le⟩ : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ i, s₀ ≤ s i := by
    rcases isEmpty_or_nonempty (Fin G.n) with h | h
    · exact ⟨1, one_pos, fun i => h.elim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min s
      exact ⟨s i₀, hs i₀, hi₀⟩
  have hMconv : ∀ i, MvPowerSeries.subst a (Λ i) ∈ Rigid.convPS Ki (Fin d) := fun i =>
    Rigid.subst_mem_convPS ⟨Λ i, r, hr, hΛr i⟩ (fun j => ⟨a j, ρ, hρ, har j⟩) ha0
  obtain ⟨ρM, hρM, hMρ⟩ :=
    Rigid.exists_common_radius (fun i => (⟨_, hMconv i⟩ : Rigid.convPS Ki (Fin d)))
  obtain ⟨ε, hε0, hεle⟩ : ∃ ε : Ki, ε ≠ 0 ∧ ‖ε‖ ≤ min s₀ (min ρ ρM) :=
    LogChart.exists_small (Fq := Fq) (Ki := Ki) (lt_min hs₀ (lt_min hρ hρM))
  have hu := fun i => (smalllog_exists_proof G i (x₀ i))
  choose u₀ hu₀ using hu
  have hεn : 0 < ‖ε‖ := norm_pos_iff.mpr hε0
  obtain ⟨M, hM⟩ : ∃ M : Fin G.n → MvPowerSeries (Fin d) Ki,
      ∀ i, M i = MvPowerSeries.subst a (Λ i) := ⟨_, fun _ => rfl⟩
  have hMε : ∀ i, MvPowerSeries.IsRestricted (fun _ => ‖ε‖) (M i) := fun i => by
    rw [hM]; exact TauCeti.MvPowerSeries.isRestricted_of_le (hMρ i) (fun _ => hεn.le)
      (fun _ => hεle.trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨L, hL⟩ : ∃ L : Fin G.n → MvPowerSeries (Fin d) Ki, ∀ i,
      L i = MvPowerSeries.C (u₀ i) + RigidGeomComp.scalePS (fun _ => ε) (M i) :=
    ⟨_, fun _ => rfl⟩
  have hL1 : ∀ i, MvPowerSeries.IsRestricted (fun _ => (1 : ℝ)) (L i) := fun i => by
    rw [hL]; exact (MvPowerSeries.isRestricted_C _ _).add
      (RigidGeomComp.isRestricted_scalePS _ (fun _ => ‖ε‖) (fun _ => rfl) (hMε i))
  -- the key identity
  have hkey : ∀ w ∈ unitBall Ki d, G.expPt Ki (fun i => evalPS (L i) w) =
      fun j => evalPS (x j) (fun k => ε * w k) := by
    intro w hw
    have hεw : ∀ k, ‖ε * w k‖ ≤ ‖ε‖ := fun k => by
      rw [norm_mul]; exact mul_le_of_le_one_right hεn.le (hw k)
    have hεs : ∀ i k, ‖ε * w k‖ ≤ s i := fun i k =>
      (hεw k).trans (hεle.trans ((min_le_left _ _).trans (hs₀le i)))
    have hερ : ∀ k, ‖ε * w k‖ ≤ ρ := fun k =>
      (hεw k).trans (hεle.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hLw : ∀ i, evalPS (L i) w = u₀ i +
        evalPS (Λ i) (fun j => evalPS (a j) (fun k => ε * w k)) := by
      intro i
      rw [hL, Rigid.evalPS_add_of_isRestricted (MvPowerSeries.isRestricted_C _ _)
        (RigidGeomComp.isRestricted_scalePS _ (fun _ => ‖ε‖) (fun _ => rfl) (hMε i)) w hw,
        LogChart.evalPS_C, RigidGeomComp.evalPS_scalePS, hM, (hsev i _ (hεs i)).2]
    have haw : ∀ j, evalPS (a j) (fun k => ε * w k) =
        evalPS (x j) (fun k => ε * w k) - x₀ j := by
      intro j
      have h := Rigid.evalPS_add_of_isRestricted (har j) (MvPowerSeries.isRestricted_C _ (x₀ j))
        (fun k => ε * w k) hερ
      rw [show a j + MvPowerSeries.C (x₀ j) = x j by rw [ha]; ring, LogChart.evalPS_C] at h
      rw [h]; ring
    have hsmall : ∀ j, ‖evalPS (a j) (fun k => ε * w k)‖ ≤ r :=
      fun j => (hsev j _ (hεs j)).1 j
    have hΛA := hΛe _ hsmall
    have hu₀' : G.expPt Ki u₀ = x₀ := funext fun i => (hu₀ i).1
    calc G.expPt Ki (fun i => evalPS (L i) w)
        = G.expPt Ki (u₀ + fun i => evalPS (Λ i) (fun j => evalPS (a j) (fun k => ε * w k))) := by
          congr 1; funext i; rw [hLw]; rfl
      _ = G.expPt Ki u₀ +
            G.expPt Ki (fun i => evalPS (Λ i) (fun j => evalPS (a j) (fun k => ε * w k))) :=
          ALProof.expPt_add G _ _
      _ = _ := by
          rw [hu₀', hΛA]; funext j; simp only [Pi.add_apply, haw]; ring
  have hερ' : ∀ w ∈ unitBall Ki d, ∀ k, ‖ε * w k‖ ≤ ρ := fun w hw k => by
    rw [norm_mul]
    exact (mul_le_of_le_one_right hεn.le (hw k)).trans
      (hεle.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hcoeff : ∀ i k, MvPowerSeries.coeff (Finsupp.single k 1) (L i) =
      ε * MvPowerSeries.coeff (Finsupp.single k 1) (x i) := by
    intro i k
    have hk0 : Finsupp.single k 1 ≠ 0 := by simp
    rw [hL, map_add, MvPowerSeries.coeff_C, if_neg hk0, zero_add, RigidGeomComp.coeff_scalePS,
      Finsupp.prod_single_index (by simp), pow_one, hM, LogChart.coeff_single_subst a ha0]
    simp only [hΛlin, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      ha, map_sub, MvPowerSeries.coeff_C, if_neg hk0, sub_zero]
    ring
  refine ⟨L, hL1, fun w hw => ?_, fun w hw w' hw' h => ?_, ?_⟩
  · rw [hkey w hw]
    exact hxV _ (hερ' w hw)
  · simp only at h
    rw [hkey w hw, hkey w' hw'] at h
    funext k
    have h1 := congrFun h (ι k)
    simp only [hxι, LogChart.evalPS_C_add_X] at h1
    exact mul_left_cancel₀ hε0 (add_left_cancel h1)
  · rw [Fintype.linearIndependent_iff]
    intro g hg k
    have h1 := congrFun hg (ι k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcoeff, hxι, map_add,
      MvPowerSeries.coeff_C, MvPowerSeries.coeff_X, Pi.zero_apply] at h1
    simp only [Finsupp.single_eq_zero, one_ne_zero, if_false, zero_add, mul_ite, mul_one,
      mul_zero, Finsupp.single_left_inj one_ne_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at h1
    exact (mul_eq_zero.mp h1).resolve_right hε0

end

end ZilberPinkCurves
