module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkCurves.Infra.Stmts
public import DrinfeldZilberPinkCurves.Infra.LogChartExists
public import DrinfeldZilberPinkLowDim.Proofs.Sec7PosFibres
public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.Universe
public import DrinfeldZilberPinkLowDim.Infra.RigidAffinoid
public import DrinfeldZilberPinkLowDim.Infra.RigidEquidim
public import DrinfeldZilberPinkLowDim.Infra.RigidFibreComp
public import DrinfeldZilberPinkLowDim.Infra.RigidBaseChange
public import DrinfeldZilberPinkLowDim.Proofs.Sec5ContinuityGen
public import DrinfeldZilberPinkLowDim.Proofs.Sec7AL
public import DrinfeldZilberPinkLowDim.Infra.GeomIrred
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.SpecialStructure
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.SpecialClosure
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval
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

/-!
# `lem:diffpos` (leaf D-DIFFPOS)

Paper: Lemma 7.4 of *The Zilber-Pink Conjecture for Curves in Products of Drinfeld Modules*.
Declaration: `diffpos_of_deps (hpos : PosStmt Fq Kb) : DiffposStmt Fq Kb`.

## Route (statement-first split)

1. `exists_logChart` (`Infra/LogChartExists.lean`, shared with P-POSALL): a `LogChart` of `X = D_{C'}`
   (`D_{C'}` irreducible of dimension `2`).
2. `fibre_finite`: every fibre of `ι(A') ∘ L` in the closed unit polydisc is finite.  Proof:
   `exists_prime_of_infinite` (an infinite subset of the unit polydisc lies in `V(𝔓)` for a prime
   `𝔓` of the Tate algebra with `dim ≥ 1`, containing the functions vanishing on the subset; minimal
   primes of a noetherian ring plus the Nullstellensatz) applied to `S = L(fibre)` (infinite since
   `e ∘ L` is injective), then `no_posdim_fibre` (Ax-Schanuel, paper's argument: `posfibres_refined`
   (copy of `Sec7PosFibres.posfibres_anomalous` keeping the rank count) and the case analysis with
   `hker`, `hrank`, `hJ`).
3. Assembly: `PosStmt` for `X = D_{C'}`, `d = 2`, rows `A'` re-indexed by `Fin (card ι)`; the
   conclusion is transported back to a `Finset ι` (`deltaExt` is invariant under re-indexing).
-/

universe u v w z

namespace ZilberPinkCurves.DiffPos

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5 ZilberPinkLowDim.Rigid Filter

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- An infinite subset `S` of the closed unit polydisc lies in `V(𝔓)` for a prime `𝔓` of the Tate
algebra of dimension `≥ 1` containing every restricted series vanishing on `S`.
Route: the ideal `I(S)` of the noetherian Tate algebra has finitely many minimal primes; by the
affinoid Nullstellensatz (`Rigid.mem_of_forall_anZeroAt`) `V(I(S)) = ⋃ V(𝔓_i)`; if all `V(𝔓_i)` were
single points, `S` would be finite; a prime of dimension `0` is maximal. -/
theorem exists_prime_of_infinite {Ki : Type u} [NormedField Ki] [IsUltrametricDist Ki]
    [CompleteSpace Ki] [IsAlgClosed Ki] {m : ℕ} (r : ℝ) (hr : IsRadius Ki (fun _ : Fin m => r)) (S : Set (Fin m → Ki))
    (hS : ∀ s ∈ S, ∀ i, ‖s i‖ ≤ r)
    (hinf : S.Infinite) :
    ∃ 𝔓 : Ideal (polydiscRing Ki (fun _ : Fin m => r)), 𝔓.IsPrime ∧
      1 ≤ ringKrullDim (polydiscRing Ki (fun _ : Fin m => r) ⧸ 𝔓) ∧
      ∀ g : polydiscRing Ki (fun _ : Fin m => r),
        (∀ s ∈ S, evalPS (g : MvPowerSeries (Fin m) Ki) s = 0) → g ∈ 𝔓 := by
  classical
  set T := polydiscRing Ki (fun _ : Fin m => r) with hT
  haveI : IsNoetherianRing T :=
    (ZilberPinkLowDim.Rigid.isAffinoidAlgebra_polydiscRing hr).isNoetherianRing
  have hSb : ∀ s : S, ∀ i, ‖s.1 i‖ ≤ (fun _ : Fin m => r) i := fun s i => hS s.1 s.2 i
  let ev : S → (T →+* Ki) := fun s =>
    MvPowerSeries.restrictedEval₂ (RingHom.id Ki) s.1 (fun _ => le_refl _) (hSb s)
  have hev : ∀ (s : S) (g : T), ev s g = evalPS (g : MvPowerSeries (Fin m) Ki) s.1 :=
    fun s g => (evalPS_eq_restrictedEval₂ g s.1 (hSb s)).symm
  let J : Ideal T := ⨅ s : S, RingHom.ker (ev s)
  have hJ : ∀ g : T, g ∈ J ↔ ∀ s ∈ S, evalPS (g : MvPowerSeries (Fin m) Ki) s = 0 := by
    intro g
    simp only [J, Submodule.mem_iInf, RingHom.mem_ker]
    exact ⟨fun h s hs => by simpa [hev] using h ⟨s, hs⟩, fun h s => by simpa [hev] using h s.1 s.2⟩
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing T J
  have hex : ∃ 𝔓 ∈ J.minimalPrimes, ¬ 𝔓.IsMaximal := by
    by_contra hcon
    push Not at hcon
    -- every point of `S` gives a minimal prime, injectively
    have hker : ∀ s : S, ∃ 𝔓 ∈ J.minimalPrimes, 𝔓 = RingHom.ker (ev s) := by
      intro s
      have hle : J ≤ RingHom.ker (ev s) := iInf_le (fun s => RingHom.ker (ev s)) s
      haveI : (RingHom.ker (ev s)).IsPrime := RingHom.ker_isPrime _
      obtain ⟨𝔓, h𝔓, hle'⟩ := Ideal.exists_minimalPrimes_le hle
      refine ⟨𝔓, h𝔓, ?_⟩
      haveI := hcon 𝔓 h𝔓
      exact (Ideal.IsMaximal.eq_of_le (hcon 𝔓 h𝔓) (RingHom.ker_ne_top _) hle')
    choose f hf1 hf2 using hker
    have hinj : Function.Injective f := by
      intro s s' h
      have h' : RingHom.ker (ev s) = RingHom.ker (ev s') := by rw [← hf2 s, ← hf2 s', h]
      ext i
      let P : MvPolynomial (Fin m) Ki := MvPolynomial.X i - MvPolynomial.C (s.1 i)
      have hP : (polyAt (0 : Fin m → Ki) (fun _ => r) P) ∈ RingHom.ker (ev s) := by
        rw [RingHom.mem_ker, hev, ← sub_zero s.1, evalPS_polyAt]
        simp [P]
      rw [h', RingHom.mem_ker, hev, ← sub_zero s'.1, evalPS_polyAt] at hP
      simp [P] at hP
      exact (sub_eq_zero.mp hP).symm
    have : (Set.univ : Set S).Finite := Set.Finite.of_injOn (f := f) (fun s _ => hf1 s) hinj.injOn
      hfin
    exact hinf (Set.finite_coe_iff.mp (Set.finite_univ_iff.mp this))
  obtain ⟨𝔓, h𝔓min, h𝔓nm⟩ := hex
  haveI h𝔓 : 𝔓.IsPrime := h𝔓min.1.1
  refine ⟨𝔓, h𝔓, ?_, fun g hg => h𝔓min.1.2 ((hJ g).2 hg)⟩
  obtain ⟨𝔪, h𝔪, h𝔓𝔪⟩ := Ideal.exists_le_maximal 𝔓 h𝔓.ne_top
  have hlt : 𝔓 < 𝔪 := lt_of_le_of_ne h𝔓𝔪 (fun h => h𝔓nm (h ▸ h𝔪))
  rw [ringKrullDim_quotient]
  refine Order.one_le_krullDim_iff.mpr ⟨⟨⟨𝔓, h𝔓⟩, ?_⟩, ⟨⟨𝔪, h𝔪.isPrime⟩, ?_⟩, ?_⟩
  · exact (PrimeSpectrum.mem_zeroLocus _ _).2 (le_refl _)
  · exact (PrimeSpectrum.mem_zeroLocus _ _).2 h𝔓𝔪
  · exact hlt


omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- `∑_j ι(b)_j u_j` over all coordinates is the sum over the block `λ`. -/
theorem sum_iotaRow (G : ProdModule Fq Kb) (Ki' : Type*) [NormedField Ki'] [Algebra Kb Ki']
    {lam : Fin G.cd.ℓ} (b : G.Idx lam → Einf G lam) (u : Fin G.n → Ki') :
    ∑ j, iotaRow G Ki' b j * u j = ∑ j : G.Idx lam, iotaE G Ki' lam (b j) * u j.1 := by
  classical
  unfold iotaRow
  simp only [dite_mul, zero_mul]
  set g : Fin G.n → Ki' := fun x => if h : G.cd.cls x = lam then
    iotaE G Ki' lam (b ⟨x, h⟩) * u x else 0 with hg
  change ∑ x, g x = _
  have h1 : ∑ x, g x = ∑ x ∈ Finset.univ.filter (fun x => G.cd.cls x = lam), g x := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : G.cd.cls x = lam
    · simp [hg, h]
    · simp [hg, h]
  rw [h1, Finset.sum_subtype (Finset.univ.filter (fun x => G.cd.cls x = lam))
    (p := fun x => G.cd.cls x = lam) (by simp) g]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [hg, dif_pos x.2]

/-- `D_{C'}` is irreducible (closure of the image of the irreducible `C' × C'` under subtraction).
TRUE; route: `isIrred_prodPts` (`WeakZilberPink.DimCoset`) and `isIrred_closure_image`
(`ZilberPinkLowDim.Projection`). -/
theorem isIrred_diffVar {N : ℕ} (C' : Set (Fin N → Kb)) (hC' : IsIrred C') :
    IsIrred (diffVar C') := by
  classical
  let P : Fin N → MvPolynomial (Fin N ⊕ Fin N) Kb := fun i =>
    MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr i)
  have himg : {z | ∃ c₁ ∈ C', ∃ c₂ ∈ C', z = c₁ - c₂} =
      WeakZilberPink.polyMap P '' DimCoset.prodPts C' C' := by
    ext z
    constructor
    · rintro ⟨c₁, h₁, c₂, h₂, rfl⟩
      refine ⟨Sum.elim c₁ c₂, DimCoset.elim_mem_prodPts h₁ h₂, ?_⟩
      funext i
      simp [WeakZilberPink.polyMap, P]
    · rintro ⟨w, ⟨h₁, h₂⟩, rfl⟩
      refine ⟨w ∘ Sum.inl, h₁, w ∘ Sum.inr, h₂, ?_⟩
      funext i
      simp [WeakZilberPink.polyMap, P]
  have hne : C'.Nonempty := Optimal.irred_nonempty hC'
  have hprod := DimCoset.isIrred_prodPts hC' hC' hne hne
  unfold diffVar zarCl
  rw [himg]
  apply DimCoset.isIrred_closure
  rw [vanishingIdeal_image_polyMap]
  haveI := hprod.2
  exact Ideal.comap_isPrime _ _

omit [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem limUnder_reindex {A₁ A₂ B₁ B₂ : Type*} [TopologicalSpace B₁] [TopologicalSpace B₂]
    (Ψ : A₂ ≃ A₁) (ΨE : B₂ ≃ₜ B₁) (c₁ : A₁ → B₁) (c₂ : A₂ → B₂)
    (hc : ∀ x, c₁ (Ψ x) = ΨE (c₂ x))
    (d₁ : A₁ → ℝ) (d₂ : A₂ → ℝ) (hd : ∀ x, d₁ (Ψ x) = d₂ x) (m : B₂) :
    limUnder (Filter.comap c₁ (nhds (ΨE m))) d₁ = limUnder (Filter.comap c₂ (nhds m)) d₂ := by
  have h1 : nhds (ΨE m) = Filter.comap ΨE.symm (nhds m) := by
    rw [← Homeomorph.map_nhds_eq ΨE m]
    exact (Filter.comap_equiv_symm ΨE.toEquiv _).symm
  have h2 : Filter.comap c₁ (nhds (ΨE m)) = Filter.map Ψ (Filter.comap c₂ (nhds m)) := by
    rw [h1, Filter.comap_comap, ← Filter.comap_equiv_symm Ψ, Filter.comap_comap]
    congr 1
    funext y
    simp only [Function.comp]
    have := hc (Ψ.symm y)
    simp at this
    rw [this]; simp
  rw [h2]
  unfold limUnder
  congr 1
  rw [Filter.map_map]
  congr 1
  funext x; exact hd x

/-- `δ_X` for rows over `E_λ` does not depend on the indexing of the rows. -/
theorem deltaE_reindex (G : ProdModule Fq Kb) (hmax : HasMaxOrders G)
    (X : Set (Fin G.n → Kb)) (hX : IsIrred X)
    {ι ι' : Type} [Fintype ι] [Fintype ι'] (hι : Fintype.card ι = vdim X) (e : ι ≃ ι')
    (blk' : ι' → Fin G.cd.ℓ) (m : ∀ j, G.Idx (blk' j) → G.E (blk' j)) :
    deltaE G G.cd.cls X (ι := ι) (fun i => blk' (e i)) (fun i => m (e i)) =
      deltaE G G.cd.cls X (ι := ι') blk' m := by
  classical
  have hex := exists_clearing G hmax G.cd.cls blk' m
  have ha := Classical.epsilon_spec hex
  set a := Classical.epsilon (IsClearing G G.cd.cls blk' m) with ha_def
  rw [deltaE_eq_of_clearing G G.cd.cls X hX hι (fun i => blk' (e i)) (fun i => m (e i))
    (fun i => a (e i)) (fun i => ha (e i))]
  show _ = (normDeg G G.cd.cls X blk' (fun j i => polyToK (a j) * (m j i : Kb)) : ℝ) /
    ∏ j, absApow G (blk' j) (a j)
  congr 1
  · congr 1
    unfold normDeg genDeg
    congr 1
    · have : (Set.range fun i => toFun X
          (rowPolyB G G.cd.cls (fun k => polyToK (a (e i)) * (m (e i) k : Kb)))) =
        Set.range fun j => toFun X (rowPolyB G G.cd.cls (fun k => polyToK (a j) * (m j k : Kb))) :=
        e.surjective.range_comp (fun j => toFun X
          (rowPolyB G G.cd.cls (fun k => polyToK (a j) * (m j k : Kb))))
      rw [this]
  · exact Equiv.prod_comp e (fun j => absApow G (blk' j) (a j))

/-- `δ_X` does not depend on the indexing of the rows (for `card ι = dim X`): `deltaE` by
`deltaE_eq_of_clearing`, then the limit along the reindexed filter. -/
theorem deltaExt_reindex (G : ProdModule Fq Kb) (hmax : HasMaxOrders G)
    (X : Set (Fin G.n → Kb)) (hX : IsIrred X)
    {ι ι' : Type} [Fintype ι] [Fintype ι'] (hι : Fintype.card ι' = vdim X) (e : ι ≃ ι')
    (blk' : ι' → Fin G.cd.ℓ) (m' : ∀ j, G.Idx (blk' j) → Einf G (blk' j))
    (blk₂ : ι → Fin G.cd.ℓ) (m₂ : ∀ i, G.Idx (blk₂ i) → Einf G (blk₂ i))
    (hb : ∀ i, blk₂ i = blk' (e i)) (hm : ∀ i, HEq (m₂ i) (m' (e i))) :
    deltaExt G G.cd.cls X (ι := ι) blk₂ m₂ = deltaExt G G.cd.cls X (ι := ι') blk' m' := by
  classical
  have hι1 : Fintype.card ι = vdim X := by rw [Fintype.card_congr e]; exact hι
  have hb' : blk₂ = fun i => blk' (e i) := funext hb
  subst hb'
  have hm' : m₂ = fun i => m' (e i) := funext fun i => eq_of_heq (hm i)
  subst hm'
  let Q : ι' → Type _ := fun j => G.Idx (blk' j) → G.E (blk' j)
  let P : ι' → Type _ := fun j => G.Idx (blk' j) → Einf G (blk' j)
  unfold deltaExt
  have key := limUnder_reindex (Ψ := (Equiv.piCongrLeft Q e).symm)
    (ΨE := (Homeomorph.piCongrLeft (Y := P) e).symm)
    (c₁ := coeRows G G.cd.cls (fun i => blk' (e i))) (c₂ := coeRows G G.cd.cls blk')
    (by intro x; funext i k; simp [coeRows])
    (deltaE G G.cd.cls X (fun i => blk' (e i))) (deltaE G G.cd.cls X blk')
    (fun x => deltaE_reindex G hmax X hX hι1 e blk' x) m'
  exact key

variable {Ki : Type u} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- An irreducible set of dimension `< 1` is a point (adapted from
`ZilberPinkLowDim.Proofs.Projection.eq_singleton_of_varDim_lt_one`, over any algebraically
closed field). -/
theorem eq_singleton_gen {C : Type*} [Field C] [IsAlgClosed C] {n : ℕ} {W : Set (Fin n → C)}
    (hW : IsIrred W) (h1 : ¬ (1 : WithBot ℕ∞) ≤ varDim W) : ∃ x, W = {x} := by
  obtain ⟨x, hx⟩ := WeakZilberPink.Optimal.irred_nonempty hW
  refine ⟨x, ?_⟩
  by_contra hne
  have hss : ({x} : Set (Fin n → C)) ⊂ W :=
    ssubset_of_subset_of_ne (Set.singleton_subset_iff.2 hx) (Ne.symm hne)
  have hlt := WeakZilberPink.Anomalous.varDim_lt_of_ssubset
    (WeakZilberPink.Anomalous.isIrred_singleton x) hW hss.subset hss.ne
  obtain ⟨k, hk⟩ := WeakZilberPink.Optimal.varDim_irred_nat hW
  obtain ⟨k', hk'⟩ := WeakZilberPink.Optimal.varDim_irred_nat
    (WeakZilberPink.Anomalous.isIrred_singleton x)
  rw [hk, hk'] at hlt
  rw [hk] at h1
  have : k' < k := by exact_mod_cast hlt
  exact h1 (by exact_mod_cast (show 1 ≤ k by omega))

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem exists_nat_of_le_nat {x : WithBot ℕ∞} {m : ℕ} (h0 : 0 ≤ x) (h : x ≤ (m : WithBot ℕ∞)) :
    ∃ k : ℕ, x = k := by
  induction x using WithBot.recBotCoe with
  | bot => exact absurd h0 (by simp)
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      exfalso
      have : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ ((m : ℕ∞) : WithBot ℕ∞) := h
      have := WithBot.coe_le_coe.mp this
      simp at this
    | coe k => exact ⟨k, rfl⟩

/-- If `V(𝔓)` is a single point then `𝔓` is maximal and `dim = 0`. -/
theorem dim_zero_of_point [CompleteSpace Ki] [IsAlgClosed Ki] {m : ℕ} (r : ℝ) (hr : IsRadius Ki (fun _ : Fin m => r))
    (𝔓 : Ideal (polydiscRing Ki (fun _ : Fin m => r))) [h𝔓 : 𝔓.IsPrime] (a₀ : Fin m → Ki)
    (h : ∀ u ∈ anZeroAt (0 : Fin m → Ki) (fun _ => r) 𝔓, u = a₀) :
    ringKrullDim (polydiscRing Ki (fun _ : Fin m => r) ⧸ 𝔓) ≤ 0 := by
  classical
  obtain ⟨a, ha⟩ := ZilberPinkLowDim.Sec7PosFibres.anZeroAt_nonempty (0 : Fin m → Ki) hr 𝔓 h𝔓
  have ha₀ : a₀ ∈ anZeroAt (0 : Fin m → Ki) (fun _ => r) 𝔓 := by rw [← h a ha]; exact ha
  have hbd : ∀ i, ‖a₀ i‖ ≤ (fun _ : Fin m => r) i := fun i => by simpa using ha₀.1 i
  let ev : polydiscRing Ki (fun _ : Fin m => r) →+* Ki :=
    MvPowerSeries.restrictedEval₂ (RingHom.id Ki) a₀ (fun _ => le_refl _) hbd
  have hev : ∀ g, ev g = evalPS (g : MvPowerSeries (Fin m) Ki) a₀ := fun g =>
    (evalPS_eq_restrictedEval₂ g a₀ hbd).symm
  have hker : 𝔓 = RingHom.ker ev := by
    ext g
    rw [RingHom.mem_ker, hev]
    constructor
    · intro hg
      simpa using ha₀.2 _ ⟨g, hg, rfl⟩
    · intro hg
      refine mem_of_forall_anZeroAt (0 : Fin m → Ki) hr 𝔓 h𝔓 g fun x hx => ?_
      rw [h x hx, sub_zero]; exact hg
  have hsurj : Function.Surjective ev := fun c =>
    ⟨algebraMap Ki _ c, MvPowerSeries.restrictedEval₂_algebraMap (RingHom.id Ki) a₀
      (fun _ => le_refl _) hbd c⟩
  haveI : 𝔓.IsMaximal := by rw [hker]; exact RingHom.ker_isMaximal_of_surjective ev hsurj
  exact (ringKrullDim_eq_zero_of_isField
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient 𝔓).mp this)).le

omit [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem varDim_univ_gen {C : Type*} [Field C] [IsAlgClosed C] {m : ℕ} :
    varDim (Set.univ : Set (Fin m → C)) = (m : WithBot ℕ∞) := by
  have hv : MvPolynomial.vanishingIdeal C (Set.univ : Set (Fin m → C)) = ⊥ := by
    ext f
    simp only [MvPolynomial.mem_vanishingIdeal_iff, Set.mem_univ, true_implies, Ideal.mem_bot]
    constructor
    · intro h
      exact MvPolynomial.funext fun x => by simpa using h x
    · rintro rfl x
      simp
  unfold varDim
  rw [hv, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Ax-Schanuel dimension count (adapted from `ZilberPinkLowDim.Sec7PosFibres.posfibres_anomalous`,
keeping the dimension of the Zariski closure `Y'` of `Y = V(𝔓)` instead of the ambient flat). -/
theorem core_ineq (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (G : ProdModule Fq Kb)
    (V : Set (Fin G.n → Kb)) (r : ℝ) (hr : IsRadius Ki (fun _ : Fin G.n => r))
    (𝔓 : Ideal (polydiscRing Ki (fun _ : Fin G.n => r))) [h𝔓 : 𝔓.IsPrime] (b' : WithBot ℕ∞)
    (hb : ringKrullDim (polydiscRing Ki (fun _ : Fin G.n => r) ⧸ 𝔓) = b') (hb1 : 1 ≤ b')
    {ι : Type} [Fintype ι] (row : ι → Fin G.n → Ki) (c : ι → Ki)
    (hfib : ∀ u ∈ anZeroAt (0 : Fin G.n → Ki) (fun _ => r) 𝔓, ∀ l, ∑ j, row l j * u j = c l)
    (hexp : ∀ u ∈ anZeroAt (0 : Fin G.n → Ki) (fun _ => r) 𝔓,
      G.expPt Ki u ∈ baseExt (Ki := Ki) V) :
    ∃ (a₀ : Fin G.n → Ki) (R₁ : G.RelSys) (V' Y' : Set (Fin G.n → Ki)) (b y v : ℕ),
      1 ≤ b ∧ a₀ ∈ anZeroAt (0 : Fin G.n → Ki) (fun _ => r) 𝔓 ∧
      IsIrred V' ∧ varDim V' = v ∧ V' ⊆ baseExt V ∧
      V' ⊆ transl (G.expPt Ki a₀) (R₁.specialSet Ki) ∧
      IsIrred Y' ∧ varDim Y' = y ∧ anZeroAt (0 : Fin G.n → Ki) (fun _ => r) 𝔓 ⊆ Y' ∧
      Y' ⊆ transl a₀ (R₁.lieSet Ki) ∧ Y' ⊆ {u | ∀ l, ∑ j, row l j * u j = c l} ∧
      b + R₁.dim ≤ y + v := by
  classical
  haveI : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  haveI : IsAlgClosed Ki := CinfField.algClosed (Fq := Fq)
  obtain ⟨a₀, ha₀⟩ := ZilberPinkLowDim.Sec7PosFibres.anZeroAt_nonempty (0 : Fin G.n → Ki) hr 𝔓 h𝔓
  set Y := anZeroAt (0 : Fin G.n → Ki) (fun _ => r) 𝔓 with hY
  set R₁ := G.relSysAnalytic 𝔓 with hR₁
  have hYlie := ZilberPinkLowDim.Sec7PosFibres.subset_transl_lieSet G (0 : Fin G.n → Ki) 𝔓 a₀ ha₀
  set V' := MvPolynomial.zeroLocus Ki (MvPolynomial.vanishingIdeal Ki (G.expPt Ki '' Y)) with hV'def
  have hV'irr : IsIrred V' :=
    DimCoset.isIrred_closure
      (ZilberPinkLowDim.Sec7PosFibres.vanishingIdeal_exp_isPrime G hr (0 : Fin G.n → Ki) 𝔓 h𝔓)
  have hsubV' : G.expPt Ki '' Y ⊆ V' := fun z hz => by
    rw [hV'def, MvPolynomial.mem_zeroLocus_iff]
    intro f hf
    exact (MvPolynomial.mem_vanishingIdeal_iff.1 hf) z hz
  have hV'V : V' ⊆ baseExt V :=
    DimCoset.closure_subset ⟨_, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hexp x hx)
  have hexpH : G.expPt Ki '' Y ⊆ transl (G.expPt Ki a₀) (R₁.specialSet Ki) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hYlie hx
    refine ⟨G.expPt Ki u, ?_, (ALProof.expPt_add G a₀ u).symm⟩
    rw [← special_exp_image_proof G R₁]
    exact ⟨u, hu, rfl⟩
  have hV'H : V' ⊆ transl (G.expPt Ki a₀) (R₁.specialSet Ki) :=
    DimCoset.closure_subset (ALProof.isZarClosed_transl _ ⟨_, rfl⟩) hexpH
  -- the Zariski closure of `Y`
  set Y' := MvPolynomial.zeroLocus Ki (MvPolynomial.vanishingIdeal Ki Y) with hY'def
  have hY'irr : IsIrred Y' :=
    isIrred_zarClosure_anZeroAt_proof (0 : Fin G.n → Ki) (fun _ => r) hr 𝔓 h𝔓 ⟨a₀, ha₀⟩
  have hYY' : Y ⊆ Y' := fun x hx => by
    rw [hY'def, MvPolynomial.mem_zeroLocus_iff]
    intro f hf
    exact (MvPolynomial.mem_vanishingIdeal_iff.1 hf) x hx
  obtain ⟨⟨hSsub, hSprime⟩, hSdim⟩ := lieSet_isConnAlgSubgroup_proof G (C := Ki) R₁
  have hY'lie : Y' ⊆ transl a₀ (R₁.lieSet Ki) :=
    DimCoset.closure_subset (ALProof.isZarClosed_transl _ hSsub.closed) hYlie
  have hAff : IsZarClosed {u : Fin G.n → Ki | ∀ l, ∑ j, row l j * u j = c l} := by
    refine ⟨Ideal.span (Set.range fun l => (∑ j, MvPolynomial.C (row l j) * MvPolynomial.X j -
      MvPolynomial.C (c l) : MvPolynomial (Fin G.n) Ki)), ?_⟩
    ext x
    rw [MvPolynomial.mem_zeroLocus_iff]
    constructor
    · intro hx p hp
      have hle : Ideal.span (Set.range fun l => (∑ j, MvPolynomial.C (row l j) *
          MvPolynomial.X j - MvPolynomial.C (c l) : MvPolynomial (Fin G.n) Ki)) ≤
          RingHom.ker (MvPolynomial.aeval x : MvPolynomial (Fin G.n) Ki →ₐ[Ki] Ki).toRingHom :=
        Ideal.span_le.2 (by
          rintro _ ⟨l, rfl⟩
          change MvPolynomial.aeval x _ = 0
          simp [sub_eq_zero]
          exact hx l)
      exact hle hp
    · intro h l
      have := h _ (Ideal.subset_span ⟨l, rfl⟩)
      simpa [sub_eq_zero] using this
  have hY'aff : Y' ⊆ {u | ∀ l, ∑ j, row l j * u j = c l} :=
    DimCoset.closure_subset hAff hfib
  -- Ax-Schanuel
  set W : Set (Fin G.n ⊕ Fin G.n → Ki) :=
    {z | (fun i => z (Sum.inl i)) ∈ Y' ∧ (fun i => z (Sum.inr i)) ∈ V'} with hWdef
  have hAS := (analyticAS_proof G hP hT (MvPolynomial.vanishingIdeal Ki W) (fun _ => r) hr 𝔓
    (fun P hP' => by
      intro g hg
      refine mem_of_forall_anZeroAt (0 : Fin G.n → Ki) hr 𝔓 h𝔓 g fun x hx => ?_
      rw [hg, ZilberPinkLowDim.Sec7PosFibres.evalPS_graphEval]
      have hz : Sum.elim x (G.expPt Ki x) ∈ W := ⟨by simpa using hYY' hx,
        by simpa using hsubV' ⟨x, hx, rfl⟩⟩
      have := (MvPolynomial.mem_vanishingIdeal_iff.1 hP') _ hz
      simpa using this)).1
  rw [varDim_closure, hb] at hAS
  have hWirr : IsIrred W := DimCoset.isIrred_prodPts hY'irr hV'irr
    (Optimal.irred_nonempty hY'irr) (Optimal.irred_nonempty hV'irr)
  obtain ⟨y, hy⟩ := Optimal.varDim_irred_nat hY'irr
  obtain ⟨v, hv⟩ := Optimal.varDim_irred_nat hV'irr
  obtain ⟨kW, hkW⟩ := Optimal.varDim_irred_nat hWirr
  have hb0 : (0 : WithBot ℕ∞) ≤ b' := le_trans (by simp) hb1
  rw [hkW] at hAS
  have hb_le : b' ≤ (kW : WithBot ℕ∞) :=
    (le_add_of_nonneg_right (Nat.cast_nonneg _ : (0 : WithBot ℕ∞) ≤ ((R₁.dim : ℕ) : WithBot ℕ∞))).trans
      hAS
  obtain ⟨b, hbb⟩ := exists_nat_of_le_nat hb0 hb_le
  rw [hbb] at hAS hb1
  have hk : ((b + R₁.dim : ℕ) : WithBot ℕ∞) ≤ varDim W := by
    rw [hkW]; exact_mod_cast hAS
  obtain ⟨s, hscard, hs⟩ := Optimal.exists_indepOn hk
  have h1 : Optimal.IndepOn Y' s.toLeft :=
    Optimal.indepOn_restrict (Z := W) Sum.inl (fun z hz => hz.1)
      (fun i => ⟨Sum.inl i.1, Finset.mem_toLeft.1 i.2⟩)
      (fun a b h => Subtype.ext (Sum.inl_injective (congrArg Subtype.val h))) (fun _ => rfl) hs
  have h2 : Optimal.IndepOn V' s.toRight :=
    Optimal.indepOn_restrict (Z := W) Sum.inr (fun z hz => hz.2)
      (fun i => ⟨Sum.inr i.1, Finset.mem_toRight.1 i.2⟩)
      (fun a b h => Subtype.ext (Sum.inr_injective (congrArg Subtype.val h))) (fun _ => rfl) hs
  have c1 : s.toLeft.card ≤ y := by
    have := Optimal.card_le_varDim_of_indepOn hY'irr h1
    rw [hy] at this; exact_mod_cast this
  have c3 : s.toRight.card ≤ v := by
    have := Optimal.card_le_varDim_of_indepOn hV'irr h2
    rw [hv] at this; exact_mod_cast this
  have hsum := Finset.card_toLeft_add_card_toRight (u := s)
  exact ⟨a₀, R₁, V', Y', b, y, v, by exact_mod_cast hb1, ha₀, hV'irr, hv, hV'V, hV'H, hY'irr, hy,
    hYY', hY'lie, hY'aff, by omega⟩

/-- **Ax-Schanuel core of `lem:diffpos`** (paper, proof of Lemma 7.4, from "Suppose that a fibre
contains an irreducible analytic germ `Y` with `dim Y ≥ 1`" to the contradiction `dim V ≥ 3`).
`Y = V(𝔓)` in the closed unit polydisc, `ι(A')` constant on `Y`, `e(Y) ⊆ D_{C'}`: impossible. -/
theorem no_posdim_fibre (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (G' : ProdModule Fq Kb)
    (C' : Set (Fin G'.n → Kb)) (hC' : IsIrred C') (hd : varDim C' = 1)
    (hJ : ∀ R : G'.RelSys, R.IsClosureOf Kb C' → R.specialSet Kb = Set.univ)
    (hD2 : varDim (diffVar C') = 2) {ι : Type} [Fintype ι] (h2 : 2 ≤ Fintype.card ι)
    (blk' : ι → Fin G'.cd.ℓ) (A' : ∀ l, G'.Idx (blk' l) → Einf G' (blk' l))
    (hrank : LinearIndependent Ki (fun l => iotaRow G' Ki (A' l)))
    (hker : ∀ R : G'.RelSys, (∀ v ∈ R.lieSet (C := Ki), ∀ l, ∑ j, iotaRow G' Ki (A' l) j * v j = 0) →
      R.dim = 0)
    (r : ℝ) (hr : IsRadius Ki (fun _ : Fin G'.n => r))
    (𝔓 : Ideal (polydiscRing Ki (fun _ : Fin G'.n => r))) [𝔓.IsPrime]
    (hdim : 1 ≤ ringKrullDim (polydiscRing Ki (fun _ : Fin G'.n => r) ⧸ 𝔓))
    (c : ι → Ki)
    (hfib : ∀ u ∈ anZeroAt (0 : Fin G'.n → Ki) (fun _ => r) 𝔓,
      ∀ l, ∑ j, iotaRow G' Ki (A' l) j * u j = c l)
    (hexp : ∀ u ∈ anZeroAt (0 : Fin G'.n → Ki) (fun _ => r) 𝔓,
      G'.expPt Ki u ∈ baseExt (Ki := Ki) (diffVar C')) : False := by
  classical
  haveI : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  haveI : IsAlgClosed Ki := CinfField.algClosed (Fq := Fq)
  obtain ⟨a₀, R₁, V', Y', b, y, v, hb1, ha₀, hV'irr, hv, hV'V, hV'H, hY'irr, hy, hYY', hY'lie,
    hY'aff, hineq⟩ := core_ineq hP hT G' (diffVar C') r hr 𝔓 _ rfl hdim
      (fun l => iotaRow G' Ki (A' l)) c hfib hexp
  have hDirr := isIrred_diffVar C' hC'
  have hExtEq : (baseExt (Ki := Ki) (diffVar C') : Set (Fin G'.n → Ki)) =
      MvPolynomial.zeroLocus Ki (MvPolynomial.vanishingIdeal Kb (diffVar C')) := by
    ext x
    rw [MvPolynomial.mem_zeroLocus_iff]
    exact ZilberPinkLowDim.RigidBaseChange.mem_baseExt_iff _ _
  have hExtIrr : IsIrred (baseExt (Ki := Ki) (diffVar C')) := by
    rw [hExtEq]
    exact ZilberPinkLowDim.Infra.GeomIrred.isIrred_zeroLocus_vanishingIdeal_ext hDirr
  have hExtDim : varDim (baseExt (Ki := Ki) (diffVar C')) = 2 := by
    rw [hExtEq, ← varDim_zeroLocus_baseChange (C := Kb) (F := Kb) Ki
      (MvPolynomial.vanishingIdeal Kb (diffVar C')),
      Intrinsic.zeroLocus_vanishingIdeal_of_closed hDirr.1, hD2]
  have hv2 : v ≤ 2 := by
    have := varDim_mono hV'V
    rw [hv, hExtDim] at this
    exact_mod_cast this
  obtain ⟨⟨hSsub, hSprime⟩, hSdim⟩ := lieSet_isConnAlgSubgroup_proof G' (C := Ki) R₁
  by_cases hcase : ∀ w ∈ R₁.lieSet Ki, ∀ l, ∑ j, iotaRow G' Ki (A' l) j * w j = 0
  · -- the analytic germ is a point
    have hd0 : R₁.dim = 0 := hker R₁ hcase
    have hy0 : y = 0 := by
      have := varDim_mono hY'lie
      rw [hy, varDim_transl, hSdim, hd0] at this
      exact_mod_cast Nat.le_zero.mp (by exact_mod_cast this)
    obtain ⟨x₀, hx₀⟩ := eq_singleton_gen hY'irr (by rw [hy, hy0]; simp)
    have := dim_zero_of_point r hr 𝔓 x₀ (fun u hu => by
      have := hYY' hu; rw [hx₀] at this; exact this)
    exact absurd (hdim.trans this) (by norm_num)
  · push Not at hcase
    obtain ⟨w, hw, l₀, hwl⟩ := hcase
    have hSirr : IsIrred (transl a₀ (R₁.lieSet Ki)) := ALProof.isIrred_transl a₀ ⟨hSsub.closed, hSprime⟩
    have hne : Y' ≠ transl a₀ (R₁.lieSet Ki) := by
      intro h
      have hmem : a₀ + w ∈ Y' := by rw [h]; exact ⟨w, hw, rfl⟩
      have h1 : ∑ j, iotaRow G' Ki (A' l₀) j * (a₀ + w) j = c l₀ := hY'aff hmem l₀
      have h0 := hfib a₀ ha₀ l₀
      apply hwl
      have hsum : ∑ j, iotaRow G' Ki (A' l₀) j * (a₀ + w) j =
          ∑ j, iotaRow G' Ki (A' l₀) j * a₀ j + ∑ j, iotaRow G' Ki (A' l₀) j * w j := by
        simp [mul_add, Finset.sum_add_distrib]
      linear_combination (-1 : Ki) * hsum + h1 - h0
    have hlt := Anomalous.varDim_lt_of_ssubset hY'irr hSirr hY'lie hne
    rw [hy, varDim_transl, hSdim] at hlt
    have hlt' : y < R₁.dim := by exact_mod_cast hlt
    have hv2' : v = 2 := by omega
    have hVeq : V' = baseExt (Ki := Ki) (diffVar C') :=
      Intrinsic.eq_of_subset_of_varDim hV'irr hExtIrr hV'V 2 (by rw [hv, hv2']) hExtDim
    rw [hVeq] at hV'H
    -- the special set of `R₁` is everything
    obtain ⟨c₀, hc₀⟩ := Optimal.irred_nonempty hC'
    obtain ⟨⟨hHsub, hHprime⟩, -⟩ := special_isConnAlgSubgroup_proof G' (C := Ki) R₁
    obtain ⟨⟨hHbsub, -⟩, hHbdim⟩ := special_isConnAlgSubgroup_proof G' (C := Kb) R₁
    have hmemD : ∀ x ∈ C', ∀ x' ∈ C',
        (fun i => algebraMap Kb Ki ((x - x') i)) ∈ baseExt (Ki := Ki) (diffVar C') := by
      intro x hx x' hx'
      rw [ZilberPinkLowDim.RigidBaseChange.mem_baseExt_iff]
      intro f hf
      have hz : x - x' ∈ diffVar C' := by
        rw [diffVar, zarCl, MvPolynomial.mem_zeroLocus_iff]
        intro g hg
        exact (MvPolynomial.mem_vanishingIdeal_iff.1 hg) _ ⟨x, hx, x', hx', rfl⟩
      have := (MvPolynomial.mem_vanishingIdeal_iff.1 hf) _ hz
      rw [show (fun i => algebraMap Kb Ki ((x - x') i)) = algebraMap Kb Ki ∘ (x - x') from rfl,
        MvPolynomial.aeval_algebraMap_apply, this, map_zero]
    have hsubH : ∀ x ∈ C', x - c₀ ∈ R₁.specialSet Kb := by
      intro x hx
      obtain ⟨h1, hh1, e1⟩ := hV'H (hmemD x hx c₀ hc₀)
      obtain ⟨h0, hh0, e0⟩ := hV'H (hmemD c₀ hc₀ c₀ hc₀)
      have hsum : (fun i => algebraMap Kb Ki ((x - c₀) i)) = h1 + -h0 := by
        have e0' : h0 = - G'.expPt Ki a₀ := by
          have : (fun i => algebraMap Kb Ki ((c₀ - c₀) i)) = 0 := by funext i; simp
          rw [this] at e0
          exact eq_neg_of_add_eq_zero_right e0
        rw [e0', ← e1]; abel
      have hH : (fun i => algebraMap Kb Ki ((x - c₀) i)) ∈ R₁.specialSet Ki := by
        rw [hsum]; exact hHsub.add_mem _ hh1 _ (hHsub.neg_mem _ hh0)
      rw [ZilberPinkLowDim.RigidBaseChange.specialSet_eq_baseExt G' R₁,
        ZilberPinkLowDim.RigidBaseChange.mem_baseExt_iff] at hH
      rw [← Intrinsic.zeroLocus_vanishingIdeal_of_closed hHbsub.closed]
      rw [MvPolynomial.mem_zeroLocus_iff]
      intro f hf
      have := hH f hf
      rwa [show (fun i => algebraMap Kb Ki ((x - c₀) i)) = algebraMap Kb Ki ∘ (x - c₀) from rfl,
        MvPolynomial.aeval_algebraMap_apply, map_eq_zero_iff _ (algebraMap Kb Ki).injective] at this
    obtain ⟨R_cl, hcl, -⟩ := special_closure_proof G' (C := Kb) C' hC'
    have hunivR : R₁.specialSet Kb = Set.univ := by
      refine Set.eq_univ_of_univ_subset ?_
      rw [← hJ R_cl hcl]
      refine hcl.2 R₁ ⟨c₀, hc₀, fun x hx => ⟨x - c₀, hsubH x hx, by simp⟩⟩
    have hd1 : R₁.dim = G'.n := by
      have h1 := hHbdim
      rw [hunivR, varDim_univ_gen] at h1
      exact_mod_cast h1.symm
    -- the affine space `ker ι(A')`
    let M : Matrix ι (Fin G'.n) Ki := Matrix.of fun l j => iotaRow G' Ki (A' l) j
    let Φ : (Fin G'.n → Ki) →ₗ[Ki] (ι → Ki) := Matrix.mulVecLin M
    have hrk : Module.finrank Ki (LinearMap.range Φ) = Fintype.card ι := by
      have h1 : Φ = Matrix.mulVecLin M := rfl
      have : M.rank = Module.finrank Ki (LinearMap.range Φ) := rfl
      rw [← this, Matrix.rank_eq_finrank_span_row]
      exact finrank_span_eq_card (by exact hrank)
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
    have hYker : Y' ⊆ transl a₀ (LinearMap.ker Φ : Set (Fin G'.n → Ki)) := by
      intro u hu
      refine ⟨u - a₀, ?_, by simp⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      funext l
      have h1 := hY'aff hu l
      have h0 := hfib a₀ ha₀ l
      simp only [Φ, M, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.zero_apply]
      rw [h1, h0, sub_self]
    have hyk : y ≤ Module.finrank Ki (LinearMap.ker Φ) := by
      have := varDim_mono hYker
      rw [hy, varDim_transl, ZilberPinkLowDim.Sec7ALProof.varDim_submodule] at this
      exact_mod_cast this
    omega


/-- Every fibre of `ι(A') ∘ L` in the closed unit polydisc is finite. -/
theorem fibre_finite (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (G' : ProdModule Fq Kb)
    (C' : Set (Fin G'.n → Kb)) (hC' : IsIrred C') (hd : varDim C' = 1)
    (hJ : ∀ R : G'.RelSys, R.IsClosureOf Kb C' → R.specialSet Kb = Set.univ)
    (hD2 : varDim (diffVar C') = 2) {ι : Type} [Fintype ι] (h2 : 2 ≤ Fintype.card ι)
    (blk' : ι → Fin G'.cd.ℓ) (A' : ∀ l, G'.Idx (blk' l) → Einf G' (blk' l))
    (hrank : LinearIndependent Ki (fun l => iotaRow G' Ki (A' l)))
    (hker : ∀ R : G'.RelSys, (∀ v ∈ R.lieSet (C := Ki), ∀ l, ∑ j, iotaRow G' Ki (A' l) j * v j = 0) →
      R.dim = 0)
    (L : Fin G'.n → MvPowerSeries (Fin 2) Ki) (hL : LogChart G' Ki (diffVar C') 2 L)
    (c : ι → Ki) :
    {z | z ∈ unitBall Ki 2 ∧ ∀ l, ∑ j, iotaRow G' Ki (A' l) j * evalPS (L j) z = c l}.Finite := by
  classical
  by_contra hfin
  haveI : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  haveI : IsAlgClosed Ki := CinfField.algClosed (Fq := Fq)
  set F := {z | z ∈ unitBall Ki 2 ∧ ∀ l, ∑ j, iotaRow G' Ki (A' l) j * evalPS (L j) z = c l}
    with hF
  have hinf : F.Infinite := hfin
  haveI : ∀ i : Fin 2, Fact (0 < (fun _ : Fin 2 => (1 : ℝ)) i) := fun _ => ⟨one_pos⟩
  let Li : Fin G'.n → MvPowerSeries.IsRestricted.subring (R := Ki) (fun _ : Fin 2 => (1 : ℝ)) :=
    fun i => ⟨L i, hL.1 i⟩
  let B : ℝ := ∑ i, ‖Li i‖
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => norm_nonneg _
  obtain ⟨a, ha⟩ : ∃ a : Ki, B < ‖a‖ := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt B (DenisAxSchanuel.CinfField.one_lt_norm_theta
      (Fq := Fq) (K := Ki))
    exact ⟨DenisAxSchanuel.theta Fq Ki ^ k, by rwa [norm_pow]⟩
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha; linarith
  set r := ‖a‖ with hr_def
  have hr : IsRadius Ki (fun _ : Fin G'.n => r) := fun _ => ⟨a, ha0, rfl⟩
  have hbd : ∀ z ∈ F, ∀ i, ‖evalPS (L i) z‖ ≤ r := by
    intro z hz i
    have h1 := ZilberPinkLowDim.RigidFibreComp.norm_evalRestrictedHom_le (Ki := Ki) z (fun j => hz.1 j) (Li i)
    rw [ZilberPinkLowDim.RigidFibreComp.evalRestrictedHom_apply] at h1
    refine h1.trans ?_
    have : ‖Li i‖ ≤ B := Finset.single_le_sum (f := fun i => ‖Li i‖)
      (fun i _ => norm_nonneg _) (Finset.mem_univ i)
    exact (this.trans ha.le)
  let u : (Fin 2 → Ki) → (Fin G'.n → Ki) := fun z i => evalPS (L i) z
  have hinjF : Set.InjOn u F := by
    intro a ha b hb hab
    exact hL.2.2.1 ha.1 hb.1 (congrArg (G'.expPt Ki) hab)
  have hSinf : (u '' F).Infinite := hinf.image hinjF
  obtain ⟨𝔓, h𝔓, hdim, hvan⟩ := exists_prime_of_infinite r hr (u '' F)
    (by rintro _ ⟨z, hz, rfl⟩ i; exact hbd z hz i) hSinf
  haveI := h𝔓
  refine no_posdim_fibre hP hT G' C' hC' hd hJ hD2 h2 blk' A' hrank hker r hr 𝔓 hdim c ?_ ?_
  · intro v hv l
    have hg := hvan (ZilberPinkLowDim.Rigid.polyAt (0 : Fin G'.n → Ki) (fun _ => r)
      (∑ j, MvPolynomial.C (iotaRow G' Ki (A' l) j) * MvPolynomial.X j - MvPolynomial.C (c l)))
      (by
        rintro _ ⟨z, hz, rfl⟩
        rw [← sub_zero (u z), ZilberPinkLowDim.Rigid.evalPS_polyAt]
        simp [hz.2 l, u])
    have h0 := hv.2 _ ⟨_, hg, rfl⟩
    rw [ZilberPinkLowDim.Rigid.evalPS_polyAt] at h0
    simpa [sub_eq_zero] using h0
  · intro v hv
    rw [ZilberPinkLowDim.RigidBaseChange.mem_baseExt_iff]
    intro g hg
    have hg' := hvan (ZilberPinkLowDim.Sec7PosFibres.expAt G' (0 : Fin G'.n → Ki) (fun _ => r)
      (MvPolynomial.map (algebraMap Kb Ki) g)) (by
        rintro _ ⟨z, hz, rfl⟩
        rw [← sub_zero (u z), ZilberPinkLowDim.Sec7PosFibres.evalPS_expAt,
          MvPolynomial.aeval_map_algebraMap]
        have hmem : G'.expPt Ki (u z) ∈ (baseExt (Ki := Ki) (diffVar C')) :=
          hL.2.1 z hz.1
        exact (ZilberPinkLowDim.RigidBaseChange.mem_baseExt_iff _ _).1 hmem g hg)
    have h0 := hv.2 _ ⟨_, hg', rfl⟩
    rw [ZilberPinkLowDim.Sec7PosFibres.evalPS_expAt,
      MvPolynomial.aeval_map_algebraMap] at h0
    exact h0

end

end DiffPos

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5 ZilberPinkLowDim.Rigid Filter DiffPos in
/-- **`lem:diffpos`** from `prop:pos`. -/
theorem diffpos_of_deps {Fq : Type w} [Field Fq] [Fintype Fq] {Kb : Type v} [Field Kb]
    [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (hpos : PosStmt.{v, w, z} Fq Kb) : DiffposStmt.{v, w, z} Fq Kb := by
  intro Ki _ _ _ _ _ _ hP hT G' hG' hmax' C' hC' hd hJ hD2 ι _ h2 blk' A' hrank hker
  have hPz : H_Pink.{z} Fq := ZilberPink.Infra.H_Pink_univ hP
  have hTz : H_Tate.{z} Fq := ZilberPink.Infra.H_Tate_univ hT
  have hDirr := isIrred_diffVar C' hC'
  have hv : vdim (diffVar C') = 2 := by
    unfold vdim; rw [hD2]; rfl
  obtain ⟨L, hL⟩ := ZilberPinkCurves.exists_logChart (Ki := Ki) G' hG' hmax' (diffVar C') hDirr 2 hv
    (by norm_num)
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hfib : ∀ c : Fin (Fintype.card ι) → Ki, {z | z ∈ unitBall Ki 2 ∧
      ∀ k, ∑ j : G'.Idx (blk' (e.symm k)), iotaE G' Ki (blk' (e.symm k)) (A' (e.symm k) j) *
        evalPS (L j.1) z = c k}.Finite := by
    intro c
    refine (fibre_finite hPz hTz G' C' hC' hd hJ hD2 h2 blk' A' hrank hker L hL (fun l => c (e l))).subset ?_
    rintro z ⟨hz, hz'⟩
    refine ⟨hz, fun l => ?_⟩
    have key : ∀ (k : Fin (Fintype.card ι)) (l : ι), e.symm k = l →
        ∑ j : G'.Idx (blk' (e.symm k)), iotaE G' Ki (blk' (e.symm k)) (A' (e.symm k) j) *
          evalPS (L j.1) z = c k →
        ∑ j : G'.Idx (blk' l), iotaE G' Ki (blk' l) (A' l j) * evalPS (L j.1) z = c (e l) := by
      intro k l hk h
      subst hk
      simpa using h
    rw [sum_iotaRow G' Ki (A' l) (fun j => evalPS (L j) z)]
    exact key (e l) l (by simp) (hz' (e l))
  obtain ⟨I, hI, hpos'⟩ := @hpos G' Ki _ _ _ _ _ _ hG' hmax' (diffVar C') hDirr 2 hv (by norm_num) (Fintype.card ι)
    (fun k => blk' (e.symm k)) (fun k => A' (e.symm k)) L hL hfib
  refine ⟨I.map e.symm.toEmbedding, by simpa using hI, ?_⟩
  let e1 : (I.map e.symm.toEmbedding) ≃ I := Equiv.subtypeEquiv e (fun a => by
    simp [Finset.mem_map_equiv])
  rw [deltaExt_reindex G' hmax' (diffVar C') hDirr (ι := (I.map e.symm.toEmbedding)) (ι' := I)
    (by simp [hI, hv]) e1 (fun k => blk' (e.symm k.1)) (fun k => A' (e.symm k.1))
    (fun l => blk' l.1) (fun l => A' l.1) (fun i => by simp [e1])
    (fun i => by
      have h : e.symm (e1 i).1 = i.1 := by simp [e1]
      rw [h])]
  exact hpos'


end ZilberPinkCurves
