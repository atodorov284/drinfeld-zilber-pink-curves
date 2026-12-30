module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkLowDim.Proofs.Sec7TruncationA
public import DrinfeldZilberPinkLowDim.Proofs.Sec7PosFibres
public import DrinfeldZilberPinkLowDim.Infra.RigidFacts
public import DrinfeldZilberPinkLowDim.Infra.RigidPeriods
public import DrinfeldZilberPinkLowDim.Proofs.SmallLog
public import DrinfeldZilberPinkLowDim.Proofs.Sec5BH
public import DrinfeldZilberPinkLowDim.Proofs.Projection
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.SpecialClosure
public import DrinfeldZilberPinkLowDim.Proofs.Sec7AL
public import TauCeti.Algebra.Field.Fin.Tuple
public import TauCeti.Algebra.Group.Hom.Instances
public import TauCeti.Algebra.Group.Hom.Lift
public import TauCeti.Algebra.MvPolynomial.Fin.Three
public import TauCeti.Algebra.MvPolynomial.Fin.Two
public import TauCeti.Algebra.MvPolynomial.Monomial
public import TauCeti.Algebra.Ring.Submonoid
public import TauCeti.Data.Fin.Sum
public import TauCeti.Data.Finsupp.Fin
public import TauCeti.Data.Finsupp.MonomialOrder.Basic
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
public import TauCeti.RingTheory.MvPowerSeries.Rename
public import TauCeti.RingTheory.MvPowerSeries.Substitution
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Basic
public import TauCeti.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.RootsOfUnity.Basic
public import TauCeti.Topology.Algebra.Module.Bounded
public import TauCeti.Topology.Algebra.Module.Submodule
public import TauCeti.Topology.Algebra.Nonarchimedean.Absorption
public import TauCeti.Topology.LiftTendstoCofinite
public import TauCeti.Topology.Order.OrderClosed
import all TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval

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
# Finite incidence fibres for charts with pivots in `G_J` (`prop:bh`, *Incidence*)

`C = C_0 × {γ}` in normal form, `ch` a chart of [LD, Section 7] with `m ≥ 1` whose pivots lie in
the `G_J`-columns. Every fibre `{z : |z| ≤ R, e(z) ∈ C, [I | M'(y)] z = Ω_Λ u(y)}` is finite
(`fibre_finite_J_proof`). An infinite fibre contains (`exists_irrAn_small`, adapted from
`ZilberPinkLowDim.Sec7Proofs.exists_irrAn_of_infinite_fibre`, `Proofs/Sec7TruncationA.lean`) an
irreducible positive-dimensional analytic set `Y` inside a polydisc of radius below the
injectivity radius of `e` (`exists_disc_radius`), so `z_Q` is constant on `Y` (`e(z_Q) = γ`), and
`Y ⊆ z₀ + L` with `L = ker [I | M'] ∩ {z_Q = 0}` of dimension `< j` (the pivot vectors lie in
`{z_Q = 0}` but not in the kernel). `lem:posfibres` (`Sec7PosFibres.posfibres_proof`) with
`m' = n - dim L > n - j` puts `e(Y)` in `C^{an, m'}`, which is empty (`anLocus_empty`): a special
coset containing `C` contains `J_C = G_J × {0}`, of dimension `j`.
-/

universe u v w

namespace ZilberPinkCurves.BHFibre

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Rigid ZilberPinkLowDim.Sec7Proofs

noncomputable section

/-! ## Coordinate subspaces -/

section Coord

variable (F : Type*) [Field F] {n : ℕ}

/-- The coordinate subspace `{w : w_i = 0 for qQ i = true}`. -/
def coordSub (qQ : Fin n → Bool) : Submodule F (Fin n → F) where
  carrier := {w | ∀ i, qQ i = true → w i = 0}
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' i _ := rfl
  smul_mem' c w hw i hi := by simp [hw i hi]

/-- `dim coordSub = #{i : qQ i = false}`. -/
theorem finrank_coordSub (qQ : Fin n → Bool) :
    Module.finrank F (coordSub F qQ) = (Finset.univ.filter fun i => qQ i = false).card := by
  classical
  let e : coordSub F qQ ≃ₗ[F] ({i // qQ i = false} → F) :=
    { toFun := fun w i => (w : Fin n → F) i
      invFun := fun v => ⟨fun i => if h : qQ i = false then v ⟨i, h⟩ else 0, fun i hi => by
        simp [hi]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun w => by
        ext i
        by_cases h : qQ i = false
        · simp [h]
        · have : qQ i = true := by simpa using h
          simp [h, w.2 i this]
      right_inv := fun v => by
        funext i
        simp [i.2] }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]

end Coord

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

variable (G : ProdModule Fq Kb)
variable {Ki : Type u} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

/-! ## `C^{an, m'} = ∅` for `m' > n - j` -/

/-- **No anomalous subvarieties** of `C` for `m' > n - j`: the only positive-dimensional
irreducible `Z ⊆ C` is `C`, and a coset `y + H_R ⊇ C` has `H_R ⊇ J_C = G_J × {0}`, so
`dim R ≥ j`, while `m'`-anomaly asks `dim R ≤ n - m' < j`. -/
theorem anLocus_empty (qQ : Fin G.n → Bool) (γ : Fin G.n → Kb) (Cv : Set (Fin G.n → Kb))
    (hnf : IsNormalFormCurve G qQ γ Cv) (m' : ℕ) (hm' : G.n < m' + jDim G qQ) :
    anLocus G Kb m' Cv = ∅ := by
  obtain ⟨-, -, hC, hd, -, -, hJ, -⟩ := hnf
  refine Set.eq_empty_of_forall_notMem fun v hv => ?_
  obtain ⟨Z, ⟨hZ, y, R, hZsub, h1, hdimZ⟩, hZV, -⟩ := hv
  have hZle : varDim Z ≤ varDim Cv := WeakZilberPink.varDim_mono hZV
  have hZC : Z = Cv := Sec5BH.eq_of_subset_of_varDim_le hZ hC hZV (by rw [hd] at hZle ⊢; exact h1)
  subst hZC
  obtain ⟨R₀, hR₀, -⟩ := WeakZilberPink.special_closure_proof G (C := Kb) Z hZ
  have hR₀J := hJ R₀ hR₀
  have hsub := Proofs.Projection.closure_subset G hR₀ hZsub
  rw [hR₀J] at hsub
  have hmono := WeakZilberPink.varDim_mono hsub
  rw [WeakZilberPink.SpecialGeneric.varDim_specialSet] at hmono
  have hcJ : (coordJ G qQ : Set (Fin G.n → Kb)) = (coordSub Kb qQ : Set (Fin G.n → Kb)) := rfl
  rw [hcJ, Sec7ALProof.varDim_submodule, finrank_coordSub] at hmono
  rw [hd] at hdimZ
  have h2 : jDim G qQ ≤ R.dim := by exact_mod_cast hmono
  have h3 : ((m' + R.dim + 1 : ℕ) : WithBot ℕ∞) ≤ ((1 + G.n : ℕ) : WithBot ℕ∞) := by
    push_cast at hdimZ ⊢; exact hdimZ
  have h3' : m' + R.dim + 1 ≤ 1 + G.n := by exact_mod_cast h3
  omega

/-! ## The injectivity radius of `e` -/

/-- **The period lattices are discrete**: there is `ρ > 0` such that `e_{φ_i}(t) = 0` and
`|t| ≤ ρ` imply `t = 0`, for every coordinate `i` (`Rigid.exists_period_discrete`). -/
theorem exists_disc_radius :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (i : Fin G.n) (t : Ki), G.expPt Ki (fun _ => t) i = 0 → ‖t‖ ≤ ρ →
      t = 0 := by
  have h : ∀ i : Fin G.n, ∃ ρ : ℝ, 0 < ρ ∧ ∀ t : Ki, G.expPt Ki (fun _ => t) i = 0 →
      ‖t‖ ≤ ρ → t = 0 := by
    intro i
    obtain ⟨ρ, hρ, hd⟩ := exists_period_discrete (Fq := Fq) (K := Ki)
      ((G.φ i).mapAlgHom (IsScalarTower.toAlgHom (RatFunc Fq) Kb Ki))
    refine ⟨ρ, hρ, fun t ht hle => hd t ?_ hle⟩
    rw [← expPt_eq_expVal]
    exact ht
  choose ρ hρ hd using h
  have hsum : 0 ≤ ∑ i, 1 / ρ i := Finset.sum_nonneg fun j _ => (one_div_pos.2 (hρ j)).le
  refine ⟨1 / (1 + ∑ i, 1 / ρ i), one_div_pos.2 (by linarith), fun i t ht hle =>
    hd i t ht (hle.trans ?_)⟩
  have hpos : 0 < 1 / ρ i := one_div_pos.2 (hρ i)
  have hs : 1 / ρ i ≤ 1 + ∑ i, 1 / ρ i := by
    have := Finset.single_le_sum (f := fun i => 1 / ρ i)
      (fun j _ => (one_div_pos.2 (hρ j)).le) (Finset.mem_univ i)
    linarith
  calc 1 / (1 + ∑ i, 1 / ρ i) ≤ 1 / (1 / ρ i) := one_div_le_one_div_of_le hpos hs
    _ = ρ i := by rw [one_div_one_div]

/-! ## Small irreducible analytic sets in infinite fibres -/

/-- **An infinite incidence fibre contains a small irreducible analytic set** (adapted from
`ZilberPinkLowDim.Sec7Proofs.exists_irrAn_of_infinite_fibre`, `Proofs/Sec7TruncationA.lean`, without
the Laurent condition and with the radius `≤ ε₀`). -/
theorem exists_irrAn_small (ch : Chart G) (P : PeriodData G Ki) (V : Set (Fin G.n → Kb)) (R : ℝ)
    (y : ch.PIdx → Ki) (hinf : (incidFibre ch P V R y).Infinite) (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    ∃ (z₀ : Fin G.n → Ki) (r : ℝ) (Y : Set (Fin G.n → Ki)) (b : ℕ),
      0 < r ∧ r ≤ ε₀ ∧ IsRadius Ki (fun _ : Fin G.n => r) ∧ 1 ≤ b ∧
      IsIrrAnSubset z₀ (fun _ => r) Y b ∧ Y.Nonempty ∧ z₀ ∈ incidFibre ch P V R y ∧
      (∀ x ∈ Y, ∀ i, ‖x i - z₀ i‖ ≤ r) ∧ Y ⊆ ZR G V R ∧
      Y ⊆ transl z₀ (LinearMap.ker (trRowLin ch (ch.Mof P y)) : Set (Fin G.n → Ki)) := by
  classical
  haveI : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  haveI : IsAlgClosed Ki := CinfField.algClosed (Fq := Fq)
  set Fb := incidFibre ch P V R y with hFb
  have hmem : ∀ z, z ∈ Fb ↔ z ∈ ZR G V R ∧ ch.rowEq (ch.Mof P y) z = ch.omegaMap P (ch.uOf y) :=
    fun z => mem_incidFibre ch P V R y z
  have hK := exists_norm_pos_lt_one_of_cinfField Fq Ki
  obtain ⟨z₁, hz₁, hz₁0⟩ := (hinf.sdiff (Set.finite_singleton (0 : Fin G.n → Ki))).nonempty
  have hRpos : 0 < R := by
    obtain ⟨i, hi⟩ : ∃ i, z₁ i ≠ 0 := by
      by_contra h
      push Not at h
      exact hz₁0 (funext h : z₁ = 0)
    exact (norm_pos_iff.mpr hi).trans_le (((hmem z₁).1 hz₁).1.1 i)
  obtain ⟨a₀, ha₀, ha₁⟩ := hK
  have ha₀' : a₀ ≠ 0 := norm_pos_iff.mp ha₀
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt R (one_lt_inv_iff₀.mpr ⟨ha₀, ha₁⟩)
  set r' : Ki := a₀⁻¹ ^ N with hr'
  have hr'0 : r' ≠ 0 := pow_ne_zero _ (inv_ne_zero ha₀')
  have hRr' : R ≤ ‖r'‖ := by
    rw [hr', norm_pow, norm_inv]; exact hN.le
  have hr'pos : 0 < ‖r'‖ := norm_pos_iff.mpr hr'0
  have hrad' : IsRadius Ki (fun _ : Fin G.n => ‖r'‖) := fun _ => ⟨r', hr'0, rfl⟩
  haveI : ∀ i : Fin G.n, Fact (0 < (fun _ : Fin G.n => ‖r'‖) i) := fun _ => ⟨hr'pos⟩
  haveI : Fact (0 < ‖r'‖) := ⟨hr'pos⟩
  obtain ⟨gens, hgens⟩ := (IsNoetherian.noetherian (MvPolynomial.vanishingIdeal Kb V) :
    (MvPolynomial.vanishingIdeal Kb V).FG)
  set M := ch.Mof P y
  set w := ch.omegaMap P (ch.uOf y)
  set J : Ideal (polydiscRing Ki (fun _ : Fin G.n => ‖r'‖)) := Ideal.span (Set.range
    (Sum.elim (fun h : gens => trCompR G h.1 r') (trRowR ch r' M w))) with hJ
  have hJev : ∀ (x : Fin G.n → Ki) (hx : ∀ k, ‖x k‖ ≤ ‖r'‖),
      J ≤ RingHom.ker (MvPowerSeries.restrictedEval₂ (RingHom.id Ki) x (fun _ => le_refl _) hx) ↔
        G.expPt Ki x ∈ baseExt V ∧ ch.rowEq M x = w := by
    intro x hx
    rw [hJ, Ideal.span_le, Set.range_subset_iff, trMem_baseExt_iff V gens hgens]
    simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, SetLike.mem_coe, RingHom.mem_ker,
      trEv_compR, trEv_rowR, sub_eq_zero, Subtype.forall, funext_iff]
  have hFJ : Fb ⊆ anZeroAt 0 (fun _ => ‖r'‖) J := by
    intro z hz
    obtain ⟨⟨hzR, hzV⟩, hzrow⟩ := (hmem z).1 hz
    have hz' : ∀ k, ‖z k‖ ≤ ‖r'‖ := fun k => (hzR k).trans hRr'
    have hle := (hJev z hz').mpr ⟨hzV, hzrow⟩
    refine ⟨fun i => by simpa using hz' i, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    rw [sub_zero, evalPS_eq_restrictedEval₂ _ z hz']
    exact hle hf
  obtain ⟨z₀, hz₀F, H⟩ :=
    exists_irrAn_of_infinite_anZero ⟨a₀, ha₀, ha₁⟩ hr'pos hrad' J Fb hinf hFJ
  obtain ⟨⟨hz₀R, hz₀V⟩, hz₀row⟩ := (hmem z₀).1 hz₀F
  obtain ⟨r, Y, b, hr, hrε, hrad, hb1, hirr, hne, hYpd, hYJ⟩ := H (min R ε₀) (lt_min hRpos hε₀)
  have hloc : ∀ x ∈ Y, (∀ i, ‖x i - z₀ i‖ ≤ r) ∧ (∀ i, ‖x i‖ ≤ R) ∧
      G.expPt Ki x ∈ baseExt V ∧ ch.rowEq M x = w := by
    intro x hx
    have hx1 : ∀ i, ‖x i - z₀ i‖ ≤ r := hYpd hx
    have hx2 := hYJ hx
    have hxd : ∀ k, ‖x k‖ ≤ ‖r'‖ := fun k => by simpa using hx2.1 k
    have hle : J ≤ RingHom.ker
        (MvPowerSeries.restrictedEval₂ (RingHom.id Ki) x (fun _ => le_refl _) hxd) := by
      intro f' hf'
      rw [RingHom.mem_ker, ← evalPS_eq_restrictedEval₂]
      simpa using hx2.2 _ ⟨f', hf', rfl⟩
    obtain ⟨hxV, hxrow⟩ := (hJev x hxd).mp hle
    refine ⟨hx1, fun i => ?_, hxV, hxrow⟩
    calc ‖x i‖ = ‖z₀ i + (x i - z₀ i)‖ := by ring_nf
      _ ≤ max ‖z₀ i‖ ‖x i - z₀ i‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ R := max_le (hz₀R i) ((hx1 i).trans (hrε.trans (min_le_left _ _)))
  refine ⟨z₀, r, Y, b, hr, hrε.trans (min_le_right _ _), hrad, hb1, hirr, hne, hz₀F,
    fun x hx => (hloc x hx).1, fun x hx => ⟨(hloc x hx).2.1, (hloc x hx).2.2.1⟩, fun x hx => ?_⟩
  obtain ⟨-, -, -, hxrow⟩ := hloc x hx
  refine ⟨x - z₀, ?_, by simp⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, trRowLin_apply, trRowLin_apply, hxrow,
    hz₀row, sub_self]

/-! ## The fibres are finite -/

/-- The `G_Q`-coordinates of a point of `C(C_∞)` are those of `γ`. -/
theorem baseExt_coordQ (qQ : Fin G.n → Bool) (γ : Fin G.n → Kb) (Cv : Set (Fin G.n → Kb))
    (hnf : IsNormalFormCurve G qQ γ Cv) (x : Fin G.n → Ki) (hx : x ∈ baseExt Cv) (i : Fin G.n)
    (hi : qQ i = true) : x i = algebraMap Kb Ki (γ i) := by
  haveI : IsAlgClosed Ki := CinfField.algClosed (Fq := Fq)
  have hf : MvPolynomial.X i - MvPolynomial.C (γ i) ∈ MvPolynomial.vanishingIdeal Kb Cv := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro c hc
    simp [hnf.2.2.2.2.2.1 c hc i hi]
  have := (RigidBaseChange.mem_baseExt_iff Cv x).1 hx _ hf
  simpa [sub_eq_zero] using this

/-- **`fibre_finite_J`** (see the module docstring). -/
theorem fibre_finite_J_proof (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (qQ : Fin G.n → Bool)
    (γ : Fin G.n → Kb) (Cv : Set (Fin G.n → Kb)) (hnf : IsNormalFormCurve G qQ γ Cv)
    (P : PeriodData G Ki) (ch : Chart G)
    (hJ : ∀ lam (i : Fin (ch.s lam)), qQ (ch.piv lam i).1 = false) (hm : 1 ≤ ch.m) (R : ℝ)
    (y : ch.PIdx → Ki) : (incidFibre ch P Cv R y).Finite := by
  classical
  haveI : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  haveI : IsAlgClosed Ki := CinfField.algClosed (Fq := Fq)
  by_contra hfin
  obtain ⟨ρd, hρd, hdisc⟩ := exists_disc_radius (Ki := Ki) G
  obtain ⟨z₀, r, Y, b, hr, hrρ, hrad, hb, hirr, ⟨x₁, hx₁⟩, hz₀F, hpd, hYZ, hYL⟩ :=
    exists_irrAn_small G ch P Cv R y hfin ρd hρd
  set L₀ := LinearMap.ker (trRowLin ch (ch.Mof P y)) with hL₀
  set L := L₀ ⊓ coordSub Ki qQ with hL
  have hz₀Z : z₀ ∈ ZR G Cv R := ((mem_incidFibre ch P Cv R y z₀).1 hz₀F).1
  -- `z_Q` is constant on `Y`
  have hYL' : Y ⊆ transl z₀ (L : Set (Fin G.n → Ki)) := by
    intro x hx
    obtain ⟨v, hv, hxv⟩ := hYL hx
    have hv' : v = x - z₀ := by rw [← hxv]; simp
    refine ⟨v, ⟨hv, fun i hi => ?_⟩, hxv⟩
    rw [hv']
    have hex : G.expPt Ki (fun _ => (x - z₀) i) i = 0 := by
      have h1 := congrFun (Sec7PosFibres.expPt_sub G x z₀) i
      have h2 : G.expPt Ki (fun _ => (x - z₀) i) i = G.expPt Ki (x - z₀) i := rfl
      rw [h2, h1, Pi.sub_apply, baseExt_coordQ G qQ γ Cv hnf _ (hYZ hx).2 i hi,
        baseExt_coordQ G qQ γ Cv hnf _ hz₀Z.2 i hi, sub_self]
    exact hdisc i _ hex ((hpd x hx i).trans hrρ)
  -- `dim L < j`
  obtain ⟨r₀⟩ : Nonempty ch.RIdx := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : ch.m = 0 := by
      unfold Chart.m
      refine Finset.sum_eq_zero fun lam _ => ?_
      by_contra hne
      exact h.elim ⟨lam, ⟨0, Nat.pos_of_ne_zero hne⟩⟩
    omega
  set p₀ := (ch.piv r₀.1 r₀.2).1 with hp₀
  have hlt : L < coordSub Ki qQ := by
    refine lt_of_le_of_ne inf_le_right fun heq => ?_
    have hmemJ : (Pi.single p₀ (1 : Ki) : Fin G.n → Ki) ∈ coordSub Ki qQ := by
      intro i hi
      have : i ≠ p₀ := by
        rintro rfl
        rw [hJ] at hi
        exact Bool.false_ne_true hi
      simp [this]
    rw [← heq] at hmemJ
    have h0 := congrFun (LinearMap.mem_ker.mp hmemJ.1) r₀
    rw [trRowLin_apply] at h0
    simp only [Chart.rowEq, Pi.zero_apply] at h0
    rw [← hp₀, Pi.single_eq_same] at h0
    have hsum : ∑ c : ch.NP r₀.1, ch.Mof P y r₀.1 r₀.2 c *
        (Pi.single p₀ (1 : Ki) : Fin G.n → Ki) c.1.1 = 0 := by
      refine Finset.sum_eq_zero fun c _ => ?_
      have hc : c.1.1 ≠ p₀ := by
        intro hc
        exact c.2 ⟨r₀.2, Subtype.ext hc.symm⟩
      simp [Pi.single_eq_of_ne hc]
    rw [hsum, add_zero] at h0
    exact one_ne_zero h0
  have hfL : Module.finrank Ki L < jDim G qQ := by
    have := Submodule.finrank_lt_finrank_of_lt hlt
    rwa [finrank_coordSub] at this
  have hjn : jDim G qQ ≤ G.n := by
    unfold jDim
    exact (Finset.card_filter_le _ _).trans (by simp)
  set m' := G.n - Module.finrank Ki L with hm'
  have hLm : Module.finrank Ki L + m' = G.n := by omega
  have hd1 : 1 ≤ m' := by omega
  have hd : varDim Cv = ((1 : ℕ) : WithBot ℕ∞) := by rw [hnf.2.2.2.1]; rfl
  have hpos := (Sec7PosFibres.posfibres_proof G hP hT hnf.1 Cv hnf.2.2.1 1 hd R m' hd1 z₀ L hLm z₀
    (fun _ => r) hrad Y b hb hirr fun x hx => ⟨hYZ hx, hYL' hx⟩).2 m' le_rfl
  have hempty := anLocus_empty G qQ γ Cv hnf m' (by omega)
  have hA : anLocus G Kb m' Cv ⊆ (∅ : Set (Fin G.n → Kb)) := by rw [hempty]
  have hAcl : IsZarClosed (∅ : Set (Fin G.n → Kb)) := ⟨⊤, by simp⟩
  have hx₁A := anLocus_baseExt_subset hP hT G Cv hnf.2.2.1 m' ∅ hAcl hA (hpos ⟨x₁, hx₁, rfl⟩)
  have h1 : (1 : MvPolynomial (Fin G.n) Kb) ∈ MvPolynomial.vanishingIdeal Kb
      (∅ : Set (Fin G.n → Kb)) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    exact hx.elim
  have := (RigidBaseChange.mem_baseExt_iff _ _).1 hx₁A _ h1
  simp at this

end

end ZilberPinkCurves.BHFibre
