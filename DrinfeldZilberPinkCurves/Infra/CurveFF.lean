module

public import DrinfeldZilberPinkLowDim.Infra.GenDegBezout
public import DrinfeldZilberPinkCurves.Infra.FibreDegree
public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.ConstantField
public import TauCeti.Algebra.Algebra.Subalgebra.Adjoin
public import TauCeti.FieldTheory.AlgebraicClosure
public import TauCeti.FieldTheory.IntermediateField.Adjoin.Basic
public import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
public import TauCeti.FieldTheory.IntermediateField.Adjoin.Transcendental
public import TauCeti.FieldTheory.IntermediateField.FieldRange
public import TauCeti.FieldTheory.IntermediateField.LinearDisjoint
public import TauCeti.FieldTheory.Minpoly.IsIntegrallyClosedIn
public import TauCeti.FieldTheory.RatFunc.Automorphism
public import TauCeti.FieldTheory.RatFunc.Transcendental
public import TauCeti.FieldTheory.Separable.SimpleRoot
public import TauCeti.FieldTheory.SeparableDegree
public import TauCeti.LinearAlgebra.LinearIndependent.Algebra
public import TauCeti.RingTheory.AlgebraTower
public import TauCeti.RingTheory.Algebraic.Basic
public import TauCeti.RingTheory.Algebraic.LinearIndependent
public import TauCeti.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.RingTheory.Localization.Away.Basic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# The function field of an irreducible curve as a Tau Ceti function field

For an irreducible curve `Γ ⊆ k̄^N` (`k̄` algebraically closed), `k̄(Γ)` is an algebraic function
field of one variable over `k̄` with exact constant field `k̄` (`TauCeti.IsFunctionField`).
Also: `genDeg Γ f = 0` iff `f` is constant on `Γ`.
-/

universe v

namespace ZilberPinkCurves.CurveFF

open ZilberPinkLowDim ZilberPinkLowDim.Sec5 ZilberPinkLowDim.GenDegBezout TauCeti WeakZilberPink

noncomputable section

variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] {N : ℕ} (Γ : Set (Fin N → Kb))

theorem trdeg_funField [Fact (MvPolynomial.vanishingIdeal Kb Γ).IsPrime] (hd : vdim Γ = 1) :
    Algebra.trdeg Kb (funField Γ) = 1 := by
  have hfin : Algebra.trdeg Kb (coordRing Γ) < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  set e : ℕ := (Algebra.trdeg Kb (coordRing Γ)).toNat with he
  have hcard : Algebra.trdeg Kb (coordRing Γ) = (e : Cardinal) :=
    (Cardinal.cast_toNat_of_lt_aleph0 hfin).symm
  have hdim : ringKrullDim (coordRing Γ) = e :=
    (DenisAxSchanuel.Var.ringKrullDim_eq_trdeg_of_fg (F := Kb) (A := coordRing Γ) e).2 hcard
  have hv : vdim Γ = e := by
    unfold vdim WeakZilberPink.varDim
    rw [hdim]; rfl
  have h := trdeg_add_eq (R := Kb) (S := coordRing Γ) (A := funField Γ)
  have : Algebra.IsAlgebraic (coordRing Γ) (funField Γ) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors (coordRing Γ))
  rw [trdeg_eq_zero (R := coordRing Γ) (A := funField Γ), add_zero] at h
  rw [← h, hcard, ← hv, hd]
  simp

theorem isFunctionField [Fact (MvPolynomial.vanishingIdeal Kb Γ).IsPrime] (hd : vdim Γ = 1) :
    IsFunctionField Kb (funField Γ) := by
  haveI : Algebra.EssFiniteType (coordRing Γ) (funField Γ) :=
    Algebra.EssFiniteType.of_isLocalization (funField Γ) (nonZeroDivisors (coordRing Γ))
  haveI : Algebra.EssFiniteType Kb (funField Γ) :=
    Algebra.EssFiniteType.comp Kb (coordRing Γ) (funField Γ)
  exact (isFunctionField_iff_trdeg_eq_one).2 (trdeg_funField Γ hd)

theorem toFun_eq_algebraMap_iff [Fact (MvPolynomial.vanishingIdeal Kb Γ).IsPrime]
    (f : MvPolynomial (Fin N) Kb) (z : Kb) :
    toFun Γ f = algebraMap Kb (funField Γ) z ↔ ∀ y ∈ Γ, MvPolynomial.eval y f = z := by
  have e : algebraMap Kb (funField Γ) z = toFun Γ (MvPolynomial.C z) := by
    show _ = algebraMap (coordRing Γ) (funField Γ) (Ideal.Quotient.mk _ (MvPolynomial.C z))
    rw [IsScalarTower.algebraMap_apply Kb (coordRing Γ) (funField Γ) z]
    rfl
  rw [e]
  constructor
  · intro h
    have h1 : Ideal.Quotient.mk (MvPolynomial.vanishingIdeal Kb Γ) f =
        Ideal.Quotient.mk (MvPolynomial.vanishingIdeal Kb Γ) (MvPolynomial.C z) :=
      IsLocalization.injective (M := nonZeroDivisors (coordRing Γ)) (funField Γ) le_rfl h
    have h2 := Ideal.Quotient.eq.1 h1
    intro y hy
    have := (MvPolynomial.mem_vanishingIdeal_iff.1 h2) y hy
    simpa [sub_eq_zero] using this
  · intro h
    show algebraMap (coordRing Γ) (funField Γ) (Ideal.Quotient.mk _ f) =
      algebraMap (coordRing Γ) (funField Γ) (Ideal.Quotient.mk _ (MvPolynomial.C z))
    congr 1
    refine Ideal.Quotient.eq.2 ?_
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro y hy
    simp [h y hy]

theorem exists_algebraMap_of_isAlgebraic {F : Type*} [Field F] [Algebra Kb F] {t : F}
    (ht : IsAlgebraic Kb t) : ∃ z : Kb, algebraMap Kb F z = t :=
  minpoly.mem_range_of_degree_eq_one Kb t
    (IsAlgClosed.degree_eq_one_of_irreducible Kb (minpoly.irreducible ht.isIntegral))

theorem genDeg_eq_zero_iff' (hΓ : IsIrred Γ) (hd : vdim Γ = 1) (f : MvPolynomial (Fin N) Kb) :
    genDeg Γ (fun _ : Unit => f) = 0 ↔ ∃ z : Kb, ∀ y ∈ Γ, MvPolynomial.eval y f = z := by
  haveI : Fact (MvPolynomial.vanishingIdeal Kb Γ).IsPrime := ⟨hΓ.2⟩
  have hF := isFunctionField Γ hd
  have hdeg : genDeg Γ (fun _ : Unit => f) =
      Module.finrank (IntermediateField.adjoin Kb {toFun Γ f}) (funField Γ) := by
    unfold genDeg
    rw [dif_pos hΓ.2, Set.range_const]
  rw [hdeg]
  constructor
  · intro h0
    by_cases hal : IsAlgebraic Kb (toFun Γ f)
    · obtain ⟨z, hz⟩ := exists_algebraMap_of_isAlgebraic hal
      exact ⟨z, (toFun_eq_algebraMap_iff Γ f z).1 hz.symm⟩
    · exfalso
      have ht : Transcendental Kb (toFun Γ f) := hal
      haveI := hF.finiteDimensional_adjoin ht
      have : 0 < Module.finrank (IntermediateField.adjoin Kb {toFun Γ f}) (funField Γ) :=
        Module.finrank_pos
      omega
  · rintro ⟨z, hz⟩
    have h1 := (toFun_eq_algebraMap_iff Γ f z).2 hz
    haveI : Algebra.Transcendental Kb (funField Γ) := ⟨hF.exists_transcendental⟩
    have hal : IsAlgebraic Kb (toFun Γ f) := by rw [h1]; exact isAlgebraic_algebraMap z
    exact hal.finrank_adjoin_eq_zero

theorem exists_nonconst_coord' (hΓ : IsIrred Γ) (hd : vdim Γ = 1) :
    ∃ j : Fin N, 0 < genDeg Γ (fun _ : Unit => (MvPolynomial.X j : MvPolynomial (Fin N) Kb)) := by
  by_contra hcon
  push_neg at hcon
  haveI : Fact (MvPolynomial.vanishingIdeal Kb Γ).IsPrime := ⟨hΓ.2⟩
  have hF := isFunctionField Γ hd
  have hc : ∀ j, ∃ z : Kb, algebraMap Kb (funField Γ) z = toFun Γ (MvPolynomial.X j) := by
    intro j
    obtain ⟨z, hz⟩ := (genDeg_eq_zero_iff' Γ hΓ hd _).1 (Nat.le_zero.1 (hcon j))
    exact ⟨z, ((toFun_eq_algebraMap_iff Γ _ z).2 hz).symm⟩
  choose z hz using hc
  have hall : ∀ q : MvPolynomial (Fin N) Kb, ∃ w : Kb, algebraMap Kb (funField Γ) w = toFun Γ q := by
    intro q
    refine ⟨MvPolynomial.aeval z q, ?_⟩
    rw [FibreDegree.toFun_eq_aeval, ← MvPolynomial.aeval_algebraMap_apply]
    · congr 2
      funext j; exact hz j
  have halg : Algebra.IsAlgebraic Kb (funField Γ) := by
    constructor
    intro x
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := coordRing Γ) x
    obtain ⟨qa, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨qb, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨wa, hwa⟩ := hall qa
    obtain ⟨wb, hwb⟩ := hall qb
    have e1 : algebraMap (coordRing Γ) (funField Γ) (Ideal.Quotient.mk _ qa) = algebraMap Kb _ wa := hwa.symm
    have e2 : algebraMap (coordRing Γ) (funField Γ) (Ideal.Quotient.mk _ qb) = algebraMap Kb _ wb := hwb.symm
    rw [e1, e2, ← map_div₀]
    exact isAlgebraic_algebraMap _
  have h1 := hF.trdeg_eq_one
  have h0 : Algebra.trdeg Kb (funField Γ) = 0 := trdeg_eq_zero (R := Kb) (A := funField Γ)
  rw [h1] at h0
  exact one_ne_zero h0

theorem krullDim_le_zero_of_succ_le (d : WithBot ℕ∞) (h : d + 1 ≤ 1) : d ≤ 0 := by
  induction d using WithBot.recBotCoe with
  | bot => simp
  | coe n =>
    induction n using ENat.recTopCoe with
    | top => exact absurd h (by decide)
    | coe m =>
      have : ((m : ℕ∞) : WithBot ℕ∞) + 1 ≤ 1 := h
      have h2 : m + 1 ≤ 1 := by exact_mod_cast this
      have : m ≤ 0 := by omega
      exact_mod_cast this

theorem ringKrullDim_coordRing [Fact (MvPolynomial.vanishingIdeal Kb Γ).IsPrime] (hd : vdim Γ = 1) :
    ringKrullDim (coordRing Γ) = 1 := by
  have hfin : Algebra.trdeg Kb (coordRing Γ) < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  set e : ℕ := (Algebra.trdeg Kb (coordRing Γ)).toNat with he
  have hcard : Algebra.trdeg Kb (coordRing Γ) = (e : Cardinal) :=
    (Cardinal.cast_toNat_of_lt_aleph0 hfin).symm
  have hdim : ringKrullDim (coordRing Γ) = e :=
    (DenisAxSchanuel.Var.ringKrullDim_eq_trdeg_of_fg (F := Kb) (A := coordRing Γ) e).2 hcard
  have hv : vdim Γ = e := by
    unfold vdim WeakZilberPink.varDim
    rw [hdim]; rfl
  rw [hdim, ← hv, hd]; rfl

theorem finite_of_dim_one {A K S : Type*} [CommRing A] [IsNoetherianRing A] [IsDomain A] [Field K]
    (hdim : ringKrullDim A = 1) (r : A) (hr : r ≠ 0) (ψ : S → (A →+* K)) (hψ : ∀ s, ψ s r = 0)
    (hinj : Function.Injective fun s => RingHom.ker (ψ s)) : Finite S := by
  have h := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (R := A) (r := r)
    (mem_nonZeroDivisors_of_ne_zero hr)
  rw [hdim] at h
  haveI : Ring.KrullDimLE 0 (A ⧸ Ideal.span {r}) := by
    rw [Ring.krullDimLE_iff]
    exact krullDim_le_zero_of_succ_le _ h
  haveI : IsArtinianRing (A ⧸ Ideal.span {r}) :=
    IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  have hfin : Finite (PrimeSpectrum (A ⧸ Ideal.span {r})) := inferInstance
  let F : S → PrimeSpectrum (A ⧸ Ideal.span {r}) := fun s =>
    ⟨RingHom.ker (Ideal.Quotient.lift (Ideal.span {r}) (ψ s) (by
      intro a ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      simp [hψ])), RingHom.ker_isPrime _⟩
  refine Finite.of_injective F fun s s' h => hinj ?_
  have h' := congrArg (fun z => z.asIdeal) h
  simp only [F] at h'
  ext x
  have := Ideal.ext_iff.1 h' (Ideal.Quotient.mk (Ideal.span {r}) x)
  simpa [RingHom.mem_ker] using this

/-- A nonzero function on an irreducible curve has finitely many zeros on it. -/
theorem finite_zeros [Fact (MvPolynomial.vanishingIdeal Kb Γ).IsPrime] (hd : vdim Γ = 1)
    (p : MvPolynomial (Fin N) Kb) (hp : ¬ ∀ y ∈ Γ, MvPolynomial.eval y p = 0) :
    {y : Fin N → Kb | y ∈ Γ ∧ MvPolynomial.eval y p = 0}.Finite := by
  classical
  set I := MvPolynomial.vanishingIdeal Kb Γ with hI
  have hr0 : (Ideal.Quotient.mk I p : coordRing Γ) ≠ 0 := by
    intro h
    apply hp
    have : p ∈ I := Ideal.Quotient.eq_zero_iff_mem.1 h
    intro y hy
    exact (MvPolynomial.mem_vanishingIdeal_iff.1 this) y hy
  let ψ : {y : Fin N → Kb // y ∈ Γ ∧ MvPolynomial.eval y p = 0} → (coordRing Γ →+* Kb) :=
    fun y => Ideal.Quotient.lift I (MvPolynomial.eval y.1 : MvPolynomial (Fin N) Kb →+* Kb)
      (fun q hq => (MvPolynomial.mem_vanishingIdeal_iff.1 hq) y.1 y.2.1)
  have hψ : ∀ y q, ψ y (Ideal.Quotient.mk I q) = MvPolynomial.eval y.1 q := fun y q => rfl
  have hfin : Finite {y : Fin N → Kb // y ∈ Γ ∧ MvPolynomial.eval y p = 0} :=
    finite_of_dim_one (ringKrullDim_coordRing Γ hd) _ hr0 ψ (fun y => by rw [hψ]; exact y.2.2) (by
      intro y y' hk
      apply Subtype.ext
      funext j
      have hmem : (Ideal.Quotient.mk I (MvPolynomial.X j - MvPolynomial.C (y.1 j)) : coordRing Γ)
          ∈ RingHom.ker (ψ y) := by
        rw [RingHom.mem_ker, hψ]; simp
      have hk' : RingHom.ker (ψ y) = RingHom.ker (ψ y') := hk
      rw [hk', RingHom.mem_ker, hψ] at hmem
      simp at hmem
      exact (sub_eq_zero.1 hmem).symm)
  exact Set.toFinite _

/-- `toFun` as a `k̄`-algebra homomorphism. -/
def toFunAlg : MvPolynomial (Fin N) Kb →ₐ[Kb] funField Γ :=
  (IsScalarTower.toAlgHom Kb (coordRing Γ) (funField Γ)).comp
    (Ideal.Quotient.mkₐ Kb (MvPolynomial.vanishingIdeal Kb Γ))

theorem toFunAlg_apply (q : MvPolynomial (Fin N) Kb) : toFunAlg Γ q = toFun Γ q := rfl

theorem eval_eq_zero_of_toFun_eq_zero [Fact (MvPolynomial.vanishingIdeal Kb Γ).IsPrime]
    {p : MvPolynomial (Fin N) Kb} (h : toFun Γ p = 0) : ∀ y ∈ Γ, MvPolynomial.eval y p = 0 := by
  intro y hy
  have := (toFun_eq_algebraMap_iff Γ p 0).1 (by rw [map_zero]; exact h) y hy
  exact this

theorem toFun_ne_zero_of_exists [Fact (MvPolynomial.vanishingIdeal Kb Γ).IsPrime]
    {p : MvPolynomial (Fin N) Kb} (h : ¬ ∀ y ∈ Γ, MvPolynomial.eval y p = 0) : toFun Γ p ≠ 0 :=
  fun h0 => h (eval_eq_zero_of_toFun_eq_zero Γ h0)

theorem not_all_eval_zero_of_toFun_ne [Fact (MvPolynomial.vanishingIdeal Kb Γ).IsPrime]
    {p : MvPolynomial (Fin N) Kb} (h : toFun Γ p ≠ 0) : ¬ ∀ y ∈ Γ, MvPolynomial.eval y p = 0 := by
  intro h0
  apply h
  have := (toFun_eq_algebraMap_iff Γ p 0).2 h0
  rwa [map_zero] at this

theorem genDeg_eq_finrank [Fact (MvPolynomial.vanishingIdeal Kb Γ).IsPrime]
    (hΓ : IsIrred Γ) (f : MvPolynomial (Fin N) Kb) :
    genDeg Γ (fun _ : Unit => f) =
      Module.finrank (IntermediateField.adjoin Kb {toFun Γ f}) (funField Γ) := by
  unfold genDeg
  rw [dif_pos hΓ.2, Set.range_const]

theorem transcendental_of_genDeg_pos [Fact (MvPolynomial.vanishingIdeal Kb Γ).IsPrime]
    (hΓ : IsIrred Γ) (hd : vdim Γ = 1) (f : MvPolynomial (Fin N) Kb)
    (hf : 0 < genDeg Γ (fun _ : Unit => f)) : Transcendental Kb (toFun Γ f) := by
  intro hal
  obtain ⟨z, hz⟩ := exists_algebraMap_of_isAlgebraic hal
  have := (genDeg_eq_zero_iff' Γ hΓ hd f).2 ⟨z, (toFun_eq_algebraMap_iff Γ f z).1 hz.symm⟩
  omega

theorem exists_common_denom [Fact (MvPolynomial.vanishingIdeal Kb Γ).IsPrime] {n : ℕ}
    (x : Fin n → funField Γ) :
    ∃ (Q : MvPolynomial (Fin N) Kb) (P : Fin n → MvPolynomial (Fin N) Kb), toFun Γ Q ≠ 0 ∧
      ∀ i, x i = toFun Γ (P i) / toFun Γ Q := by
  classical
  have h1 : ∀ i, ∃ a b : MvPolynomial (Fin N) Kb, toFun Γ b ≠ 0 ∧ x i = toFun Γ a / toFun Γ b := by
    intro i
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := coordRing Γ) (x i)
    obtain ⟨qa, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨qb, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine ⟨qa, qb, ?_, hab.symm⟩
    have : (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal Kb Γ) qb) ≠ 0 :=
      nonZeroDivisors.ne_zero hb
    intro h0
    apply this
    exact IsLocalization.injective (M := nonZeroDivisors (coordRing Γ)) (funField Γ) le_rfl
      (h0.trans (map_zero _).symm)
  choose a b hb hx using h1
  refine ⟨∏ i, b i, fun i => a i * ∏ j ∈ Finset.univ.erase i, b j, ?_, fun i => ?_⟩
  · have : toFun Γ (∏ i, b i) = ∏ i, toFun Γ (b i) := map_prod (toFunAlg Γ) _ _
    rw [this]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hb i
  · have e1 : toFun Γ (∏ i, b i) = toFun Γ (b i) * ∏ j ∈ Finset.univ.erase i, toFun Γ (b j) := by
      have : toFun Γ (∏ i, b i) = ∏ i, toFun Γ (b i) := map_prod (toFunAlg Γ) _ _
      rw [this, Finset.mul_prod_erase _ (fun j => toFun Γ (b j)) (Finset.mem_univ i)]
    have e2 : toFun Γ (a i * ∏ j ∈ Finset.univ.erase i, b j) =
        toFun Γ (a i) * ∏ j ∈ Finset.univ.erase i, toFun Γ (b j) := by
      simp only [← toFunAlg_apply, map_mul, map_prod]
    rw [e1, e2, hx i]
    have hne : ∏ j ∈ Finset.univ.erase i, toFun Γ (b j) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ => hb j
    field_simp [hb i]

end

end ZilberPinkCurves.CurveFF
