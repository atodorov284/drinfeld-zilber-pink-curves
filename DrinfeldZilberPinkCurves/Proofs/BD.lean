module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkCurves.Infra.Stmts
public import DrinfeldZilberPinkCurves.Proofs.NFRel
public import DrinfeldZilberPinkCurves.Proofs.Rigid
public import DrinfeldZilberPinkLowDim.Infra.RigidFacts
public import DrinfeldZilberPinkLowDim.Proofs.Multiplicity

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# `thm:bd` (leaf W-BD of the zp-curves formalization)

Manuscript: *The Zilber-Pink Conjecture for Curves in Products of Drinfeld Modules*, release v0.1.0,
Theorem 7.1 (`thm:bd`), the paragraph after it and its proof (Section 7). Target:
`bd_of_deps (hbh : BhFiniteStmt Fq Kb) (hrel : NfrelStmt Fq Kb) (hlim : LimitStmt Fq Kb)
(hquot : QuotientStmt Fq Kb) (hrig : RigidPairsStmt Fq Kb) : BdStmt Fq Kb`.

## Route

`[K(x):K] = [K(x):K]_sep [K(x):K]_insep`, and `[K(x):K]_insep` is bounded on `Opt₀(Cv)` by
[LD, Cor 6.2] (`ZilberPinkLowDim.insep_bound_proof`). Suppose `[K(x):K]_sep` is unbounded.

* `exists_bdSetting`: optimal points `x_i` with strictly increasing separable degree; `bh_finite`
  forces `ĥ(x_i) → ∞`; passing to a subsequence makes the split `s_λ(x_i)` constant
  (`NFRel.sDeg_le_card`) and `ĥ(x_i) > 0`. With the hyperfilter `U` and `M_i = ĥ(x_i)` this is
  `BDSetting`.
* `sepDeg_eventually_le`: `limit`, `quotient` and `rigid_pairs` (for an adversarial `σ_i`) show that
  for `U`-almost all `i` every conjugate `τ x_i` satisfies `π(τ x_i) - π(x_i) ∈ 𝔖`; the conjugates
  lie on `Cv` (defined over `K`), so they lie in at most `|𝔖|` fibres of `π` on `Cv`, each of size
  at most `b`. Hence `[K(x_i):K]_sep = #{τ x_i} ≤ |𝔖| b` (`Rigid.ncard_conjSet`).

The two contradict each other. `hrel : NfrelStmt` is not used (the split bound comes from the
proved `NFRel.sDeg_le_card`).
-/

universe v w z

namespace ZilberPinkCurves.BD

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim Filter

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- **Orbit counting.** If every conjugate `τ x` (`τ ∈ Aut(k̄/K)`) satisfies
`π(τ x) - π(x) ∈ 𝔖` with `𝔖` finite, `x` lies on `Cv` defined over `K`, and the fibres of `π` on
`Cv` have at most `b` points, then `[K(x):K]_sep ≤ |𝔖| b`. -/
theorem sepDeg_le_of_orbit (K : IntermediateField (RatFunc Fq) Kb) {n m : ℕ} {Cv : Set (Fin n → Kb)}
    (hCK : IsDefinedOver K Cv) {x : Fin n → Kb} (hx : x ∈ Cv)
    (π : Fin m → MvPolynomial (Fin n) Kb) {Sg : Set (Fin m → Kb)} (hSg : Sg.Finite) (b : ℕ)
    (hb : ∀ z, (Cv ∩ polyMap π Kb ⁻¹' {z}).Finite ∧ (Cv ∩ polyMap π Kb ⁻¹' {z}).ncard ≤ b)
    (horb : ∀ τ : Kb ≃ₐ[K] Kb, polyMap π Kb (fun j => τ (x j)) - polyMap π Kb x ∈ Sg) :
    sepDeg K x ≤ Sg.ncard * b := by
  classical
  rw [← Rigid.ncard_conjSet K x]
  have hsub : Rigid.conjSet K x ⊆
      ⋃ c ∈ hSg.toFinset, Cv ∩ polyMap π Kb ⁻¹' {polyMap π Kb x + c} := by
    rintro _ ⟨τ, rfl⟩
    refine Set.mem_biUnion (x := polyMap π Kb (fun j => τ (x j)) - polyMap π Kb x)
      (hSg.mem_toFinset.2 (horb τ)) ⟨Rigid.galois_mem_of_definedOver K hCK τ hx, ?_⟩
    simp
  have hfin : (⋃ c ∈ hSg.toFinset, Cv ∩ polyMap π Kb ⁻¹' {polyMap π Kb x + c}).Finite :=
    Set.Finite.biUnion hSg.toFinset.finite_toSet fun c _ => (hb _).1
  calc (Rigid.conjSet K x).ncard
      ≤ (⋃ c ∈ hSg.toFinset, Cv ∩ polyMap π Kb ⁻¹' {polyMap π Kb x + c}).ncard :=
        Set.ncard_le_ncard hsub hfin
    _ ≤ ∑ c ∈ hSg.toFinset, (Cv ∩ polyMap π Kb ⁻¹' {polyMap π Kb x + c}).ncard :=
        Finset.set_ncard_biUnion_le _ _
    _ ≤ ∑ c ∈ hSg.toFinset, b := Finset.sum_le_sum fun c _ => (hb _).2
    _ = Sg.ncard * b := by rw [Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card _ hSg]

/-- **The sequence of Section 7.** If `[K(x):K]_sep` is unbounded on `Opt₀(Cv)`, there is a
`BDSetting` whose points have separable degree tending to infinity along `U`. -/
theorem exists_bdSetting (hbh : BhFiniteStmt.{v, w, z} Fq Kb) (G : ProdModule Fq Kb)
    {Ki : Type z} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
    [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]
    (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hPR : H_PinkRutsche Fq Kb)
    (hBG : H_BosserGalateau Fq Kb) (hBK : H_BinyaminiKato Fq Ki) (qQ : Fin G.n → Bool)
    (γ : Fin G.n → Kb) (Cv : Set (Fin G.n → Kb)) (hnf : IsNormalFormCurve G qQ γ Cv)
    (hj : 2 ≤ jDim G qQ) (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (hCK : IsDefinedOver K Cv) (hγK : ∀ i, γ i ∈ K)
    (hcon : ∀ D : ℕ, ∃ x ∈ optimalPoints G Kb Cv, D < sepDeg K x) :
    ∃ (U : Ultrafilter ℕ) (M : ℕ → ℝ) (x : ℕ → Fin G.n → Kb) (S : Fin G.cd.ℓ → ℕ),
      BDSetting G qQ γ Cv K U M x S ∧ ∀ D : ℕ, ∀ᶠ i in (U : Filter ℕ), D < sepDeg K (x i) := by
  classical
  choose f hfopt hfD using hcon
  -- points with strictly increasing separable degree
  let y : ℕ → Fin G.n → Kb := fun i => Nat.rec (f 0) (fun _ yi => f (sepDeg K yi)) i
  have hy0 : y 0 = f 0 := rfl
  have hys : ∀ i, y (i + 1) = f (sepDeg K (y i)) := fun i => rfl
  have hyopt : ∀ i, y i ∈ optimalPoints G Kb Cv := by
    intro i; cases i with
    | zero => exact hfopt 0
    | succ i => rw [hys]; exact hfopt _
  have hymono : StrictMono fun i => sepDeg K (y i) :=
    strictMono_nat_of_lt_succ fun i => by
      show sepDeg K (y i) < sepDeg K (y (i + 1)); rw [hys]; exact hfD _
  have hyinj : Function.Injective y := fun a b h => hymono.injective (by simp only [h])
  -- finitely many indices below each height
  have hylow : ∀ h₀ : ℝ, {i | hhat G (y i) ≤ h₀}.Finite := fun h₀ =>
    (hbh G (Ki := Ki) hP hT hPR hBG hBK qQ γ Cv hnf h₀).preimage hyinj.injOn |>.subset
      fun i hi => ⟨hyopt i, hi⟩
  -- constant split
  let sp : ℕ → ∀ lam : Fin G.cd.ℓ, Fin (Fintype.card {j : G.Idx lam // qQ j.1 = false} + 1) :=
    fun i lam => ⟨sDeg G Kb lam (y i), Nat.lt_succ_of_le
      (NFRel.sDeg_le_card G hP hT qQ γ Cv hnf (y i) (hyopt i) lam)⟩
  obtain ⟨s₀, hs₀⟩ := Finite.exists_infinite_fiber sp
  have hs₀' : (sp ⁻¹' {s₀}).Infinite := Set.infinite_coe_iff.1 hs₀
  set I : Set ℕ := {i | sp i = s₀ ∧ 0 < hhat G (y i)} with hI
  have hIinf : I.Infinite := by
    have : sp ⁻¹' {s₀} ⊆ I ∪ {i | hhat G (y i) ≤ 0} := by
      intro i hi
      by_cases h : 0 < hhat G (y i)
      · exact Or.inl ⟨hi, h⟩
      · exact Or.inr (not_lt.1 h)
    exact fun hfin => hs₀' ((hfin.union (hylow 0)).subset this)
  let e : ℕ → ℕ := Nat.nth (· ∈ I)
  have hemono : StrictMono e := Nat.nth_strictMono hIinf
  have heI : ∀ i, e i ∈ I := Nat.nth_mem_of_infinite hIinf
  let x : ℕ → Fin G.n → Kb := fun i => y (e i)
  have hxinj : Function.Injective x := hyinj.comp hemono.injective
  have hxmono : StrictMono fun i => sepDeg K (x i) := hymono.comp hemono
  refine ⟨hyperfilter ℕ, fun i => hhat G (x i), x, fun lam => (s₀ lam : ℕ), ⟨hnf, hK, hCK, hγK, hj,
    ⟨hyperfilter_le_cofinite, fun i => (heI i).2, ?_⟩, fun i => hyopt _, hxinj, fun i => rfl,
    fun i lam => ?_⟩, fun D => ?_⟩
  · rw [tendsto_atTop]
    intro h₀
    have hfin : {i | hhat G (x i) ≤ h₀}.Finite :=
      ((hylow h₀).preimage hemono.injective.injOn).subset fun i hi => hi
    rw [← Nat.cofinite_eq_atTop]
    filter_upwards [hfin.eventually_cofinite_notMem] with i hi
    exact (not_le.1 hi).le
  · have h := congrFun (heI i).1 lam
    exact congrArg Fin.val h
  · have hfin : {i : ℕ | i ≤ D}.Finite := Set.finite_le_nat D
    filter_upwards [hyperfilter_le_cofinite (hfin.eventually_cofinite_notMem)] with i hi
    exact lt_of_lt_of_le (not_le.1 hi) (hxmono.id_le i)


/-- **The degree bound along the ultrafilter** (proof of `thm:bd`, after `lem:quotient` and
`prop:rigid`): for `U`-most `i`, `[K(x_i):K]_sep ≤ |𝔖| b`. -/
theorem sepDeg_eventually_le (hlim : LimitStmt Fq Kb) (hquot : QuotientStmt.{v, w, z} Fq Kb)
    (hrig : RigidPairsStmt.{v, w, z} Fq Kb) (G : ProdModule Fq Kb) (p : ℕ) [Fact p.Prime]
    [CharP Kb p] [PerfectRing Kb p] (w' : ℕ)
    {Ki : Type z} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
    [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]
    (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hSiu : H_Siu2 Kb) (hZO : H_ZywinaOpen Fq Kb)
    (hZS : H_ZywinaStruct Fq Kb) (hcross : CrossHyp Fq Kb G) (hq : Fintype.card Fq = p ^ w')
    (qQ : Fin G.n → Bool) (γ : Fin G.n → Kb) (Cv : Set (Fin G.n → Kb))
    (K : IntermediateField (RatFunc Fq) Kb) (U : Ultrafilter ℕ) (M : ℕ → ℝ)
    (x : ℕ → Fin G.n → Kb) (S : Fin G.cd.ℓ → ℕ) (hbd : BDSetting G qQ γ Cv K U M x S) :
    ∃ D : ℕ, ∀ᶠ i in (U : Filter ℕ), sepDeg K (x i) ≤ D := by
  classical
  obtain ⟨A, xs, T, hAJ, hAid, -, -, hxs, hAu, hD⟩ :=
    hlim G p w' hP hT hZO hZS hcross hq qQ γ Cv K U M x S hbd
  obtain ⟨G', π, blk', A', hQ⟩ :=
    hquot G p w' (Ki := Ki) hP hT hq qQ γ Cv K U M x S hbd A xs hAJ hAid hxs hAu hD
  set C' := zarCl (polyMap π Kb '' Cv) with hC'
  have hstab : (stabSet C').Finite := hQ.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨b, hb⟩ := hQ.2.2.2.2.2.1
  have hall : ∀ᶠ i in (U : Filter ℕ), ∀ τ : Kb ≃ₐ[K] Kb,
      polyMap π Kb (fun j => τ (x i j)) - polyMap π Kb (x i) ∈ stabSet C' := by
    by_contra hneg
    rw [Filter.not_eventually, Ultrafilter.frequently_iff_eventually] at hneg
    let σ : ℕ → (Kb ≃ₐ[K] Kb) := fun i =>
      if h : ∃ τ : Kb ≃ₐ[K] Kb, polyMap π Kb (fun j => τ (x i j)) - polyMap π Kb (x i) ∉ stabSet C'
      then h.choose else AlgEquiv.refl
    obtain ⟨c, hc, hev⟩ :=
      hrig G p w' (Ki := Ki) hP hT hSiu hq qQ γ Cv K U M x S hbd xs hxs G' π blk' A' hQ σ
    obtain ⟨i, hi1, hi2⟩ := (hneg.and hev).exists
    have h : ∃ τ : Kb ≃ₐ[K] Kb, polyMap π Kb (fun j => τ (x i j)) - polyMap π Kb (x i) ∉ stabSet C' := by
      simpa only [not_forall] using hi1
    have hσ : σ i = h.choose := dif_pos h
    rw [hσ] at hi2
    exact h.choose_spec (hi2 ▸ hc)
  refine ⟨(stabSet C').ncard * b, ?_⟩
  filter_upwards [hall] with i hi
  exact sepDeg_le_of_orbit K hbd.defC ((hbd.opt i).2.1 rfl) π hstab b hb hi

/-- **`thm:bd`** from `bh_finite`, `nfrel`, `limit`, `quotient` and `rigid_pairs`. (`hrel` is not
used: see the module docstring.) -/
theorem bd_of_deps (hbh : BhFiniteStmt.{v, w, z} Fq Kb) (hrel : NfrelStmt Fq Kb)
    (hlim : LimitStmt Fq Kb) (hquot : QuotientStmt.{v, w, z} Fq Kb)
    (hrig : RigidPairsStmt.{v, w, z} Fq Kb) : BdStmt.{v, w, z} Fq Kb := by
  classical
  intro G Ki _ _ _ _ _ _ hP hT hSiu hPR hBG hBK hZO hZS hcross qQ γ Cv hnf hj K hK hCK hγK
  obtain ⟨N₀, hN₀⟩ := insep_bound_proof G hP hT hnf.1 hnf.2.1 K hK Cv hnf.2.2.1 hCK
  suffices hsep : ∃ D : ℕ, ∀ x ∈ optimalPoints G Kb Cv, sepDeg K x ≤ D by
    obtain ⟨D, hD⟩ := hsep
    refine ⟨D * N₀, fun x hx => ?_⟩
    have hmul : fullDeg K x = sepDeg K x * insepDeg K x :=
      (Field.finSepDegree_mul_finInsepDegree K (IntermediateField.adjoin K (Set.range x))).symm
    rw [hmul]
    exact Nat.mul_le_mul (hD x hx) (hN₀ x hx)
  by_contra hcon
  have hcon' : ∀ D : ℕ, ∃ x ∈ optimalPoints G Kb Cv, D < sepDeg K x := by
    intro D
    by_contra h
    exact hcon ⟨D, fun x hx => not_lt.1 fun hlt => h ⟨x, hx, hlt⟩⟩
  -- the characteristic
  let p := ringChar Fq
  haveI : CharP Fq p := ringChar.charP Fq
  haveI hpF : Fact p.Prime := ⟨CharP.char_is_prime Fq p⟩
  have hinj : Function.Injective ((algebraMap (RatFunc Fq) Kb).comp
      (algebraMap Fq (RatFunc Fq))) := by
    rw [RingHom.coe_comp]
    exact (algebraMap (RatFunc Fq) Kb).injective.comp (algebraMap Fq (RatFunc Fq)).injective
  haveI : CharP Kb p := charP_of_injective_ringHom hinj p
  obtain ⟨w', -, hq⟩ := FiniteField.card Fq p
  obtain ⟨U, M, x, S, hbd, hsep⟩ :=
    exists_bdSetting hbh G (Ki := Ki) hP hT hPR hBG hBK qQ γ Cv hnf hj K hK hCK hγK hcon'
  obtain ⟨D, hD⟩ := sepDeg_eventually_le hlim hquot hrig G p (w' : ℕ) (Ki := Ki) hP hT hSiu hZO hZS
    hcross hq qQ γ Cv K U M x S hbd
  obtain ⟨i, h1, h2⟩ := ((hsep D).and hD).exists
  omega

end ZilberPinkCurves.BD
