module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkCurves.Infra.Stmts
public import DrinfeldZilberPinkCurves.Infra.PosAllChart
public import DrinfeldZilberPinkCurves.Proofs.DiffPos
public import DrinfeldZilberPinkLowDim.Proofs.Optimal
public import DrinfeldZilberPinkLowDim.Proofs.Quotient
public import DrinfeldZilberPinkLowDim.Infra.RigidBaseChange
public import DrinfeldZilberPinkCurves.Proofs.BHIso
public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.Universe
public import DrinfeldZilberPinkLowDim.Unified.Foundations.Cinf
public import DrinfeldZilberPinkLowDim.Proofs.HeadlineFinal
public import DrinfeldZilberPinkLowDim.Proofs.Sec5BHPos
public import DrinfeldZilberPinkLowDim.Proofs.PointClosure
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
# `cor:posall` and `cor:offan` (leaf P-POSALL)

Paper: Corollaries 4.3 and 4.4 of *The Zilber-Pink Conjecture for Curves in Products of Drinfeld
Modules*. Declarations: `posall_of_deps (hpos : PosStmt Fq Kb) : PosallStmt Fq Kb`,
`offan_a_of_deps`, `offan_b_of_deps`.

## Route for `posall`

If `X` fails (i)_s:
1. `exists_not_mem_anLocus`: `X^{an,s} ≠ X` (the finite union of the proof of [LD, Lemma 4.5],
   copied from `ZilberPinkLowDim.anLocus_closed_general`: if `X ⊆ X^{an,s}` then `X` lies in one
   of the finitely many closed loci, which is (i)_s).
2. `X^{an,s}` is closed ([LD, Lemma 4.5]), so some `g ∈ I(X^{an,s}) ∖ I(X)`;
   `exists_logChart_avoid` (`Infra/PosAllChart.lean`) gives a chart `L` with `g ∘ e ∘ L ≠ 0`, and
   `X(C_∞)^{an,s} ⊆ X^{an,s}(C_∞)` (`RigidBaseChange.anLocus_baseExt_subset_proof`), so the chart
   misses `X(C_∞)^{an,s}`.
3. `fibre_finite_off`: an infinite fibre of `ι(Ψ) ∘ L` gives a prime `𝔓` of the Tate algebra of
   dimension `≥ 1` with a point of the fibre on `V(𝔓)`, and Ax-Schanuel (`core_ineq'`, copied from
   `DiffPos.core_ineq`) makes the Zariski closure of `e(V(𝔓))` an `s`-anomalous subvariety
   (since `ι(Ψ)` has rank `s`, `linIndep_iotaRow_of_isReg`), through a point of the chart.
4. `PosStmt` applies; its `d` rows give `δ^{(S)}_X(Ψ) > 0`.
-/

universe u v w z

namespace ZilberPinkCurves.PosAll

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5 ZilberPinkLowDim.Rigid ZilberPinkLowDim.OptimalProofs Filter

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- The anomalous locus lies in finitely many loci `{v : dim_v (Y ∩ (v + H_R)) ≥ e_R}` (the
inclusion `⊆` of the proof of `ZilberPinkLowDim.anLocus_closed_general`, `Proofs/Optimal.lean`,
copied). -/
theorem anLocus_subset_loci (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C]
    [Algebra Kb C] (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq)
    (Y : Set (Fin G.n → C)) (hY : IsIrred Y) (s : ℕ) :
    ∃ Sig : Set G.RelSys, Sig.Finite ∧ anLocus G C s Y ⊆
      ⋃ R ∈ Sig, Anomalous.locus Y (R.specialSet C) (max 1 (s + R.dim + 1 - G.n)) := by
  classical
  obtain ⟨Sig, hSig, hSigW⟩ := sigmaSet_finite G hP hT Y hY
  refine ⟨Sig, hSig, ?_⟩
  rintro v ⟨Z, ⟨hZ, y, J, hZJ, h1, hlt⟩, hZY, hvZ⟩
  obtain ⟨dZ, hdZ, hdZn⟩ := dimNat G hZ
  -- choose `W ⊇ Z` minimizing `dim J_W - dim W`, then maximizing `dim W`
  let Pm : ℕ → Prop := fun m => ∃ W : Set (Fin G.n → C), IsIrred W ∧ Z ⊆ W ∧ W ⊆ Y ∧
    ∃ d : ℕ, varDim W = d ∧ (G.closureDim C W + G.n - d) * (G.n + 1) + (G.n - d) = m
  have hPm : ∃ m, Pm m := ⟨_, Z, hZ, subset_rfl, hZY, dZ, hdZ, rfl⟩
  obtain ⟨W, hW, hZW, hWY, dW, hdW, hm⟩ := Nat.find_spec hPm
  have hdWn : dW ≤ G.n := by
    obtain ⟨d, hd, hdn⟩ := dimNat G hW
    rw [hdW] at hd
    have : dW = d := by exact_mod_cast hd
    omega
  have hmin : ∀ m, Pm m → Nat.find hPm ≤ m := fun m hm => Nat.find_min' hPm hm
  have hWopt : G.IsWeaklyOptimal C W Y := by
    refine ⟨hW, hWY, fun W' hW' hWW' hW'Y hne => ?_⟩
    obtain ⟨d', hd', hd'n⟩ := dimNat G hW'
    have hlt' : dW < d' := by
      have := Anomalous.varDim_lt_of_ssubset hW hW' hWW' (Ne.symm hne)
      rw [hdW, hd'] at this
      exact_mod_cast this
    rw [hd', hdW]
    by_contra hcon
    have hcon' : G.closureDim C W' + dW ≤ G.closureDim C W + d' := by
      rw [not_lt] at hcon
      exact_mod_cast hcon
    have := hmin _ ⟨W', hW', hZW.trans hWW', hW'Y, d', hd', rfl⟩
    rw [← hm] at this
    have hlex := Anomalous.lex_lt (N := G.n + 1)
      (show G.closureDim C W' + G.n - d' ≤ G.closureDim C W + G.n - dW by omega)
      (show G.n - d' < G.n - dW by omega)
    omega
  obtain ⟨RW, hRW, hRWx, hcW⟩ := closureDim_spec G W hW
  obtain ⟨R', hR'Sig, hset, hdimeq⟩ := hSigW W RW hWopt hRW
  have hcZ : G.closureDim C Z ≤ J.dim :=
    Nat.sInf_le ⟨J, rfl, v, hvZ, SpecialGeneric.subset_transl_of_mem C J hZJ hvZ⟩
  have hmZ := hmin _ ⟨Z, hZ, subset_rfl, hZY, dZ, hdZ, rfl⟩
  rw [← hm] at hmZ
  have hAW := Anomalous.le_of_lex_le (show G.n - dZ < G.n + 1 by omega) hmZ
  have h1' : 1 ≤ dZ := by rw [hdZ] at h1; exact_mod_cast h1
  have hlt'' : s + J.dim + 1 ≤ dZ + G.n := by rw [hdZ] at hlt; exact_mod_cast hlt
  have hdZW : dZ ≤ dW := by
    have := varDim_mono hZW
    rw [hdZ, hdW] at this
    exact_mod_cast this
  refine Set.mem_biUnion hR'Sig ⟨W, hW, hZW hvZ, hWY, ?_, ?_⟩
  · rw [hset]; exact hRWx v (hZW hvZ)
  · rw [hdW, hdimeq]
    exact_mod_cast (show max 1 (s + RW.dim + 1 - G.n) ≤ dW by omega)

/-- If `X ⊆ X^{an,s}` then `X` satisfies (i)_s: `X` lies in one of the finitely many closed loci of
`anLocus_subset_loci`. -/
theorem altI_of_subset_anLocus (G : ProdModule Fq Kb) (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq)
    (X : Set (Fin G.n → Kb)) (hX : IsIrred X) (s : ℕ) (h : X ⊆ anLocus G Kb s X) :
    AltI G X s := by
  classical
  obtain ⟨Sig, hSig, hsub⟩ := anLocus_subset_loci G (C := Kb) hP hT X hX s
  obtain ⟨R, -, hR⟩ := QuotientProof.subset_of_subset_biUnion_irred hX Sig hSig _
    (fun R _ => Anomalous.isZarClosed_locus hX.1 (SpecialGeneric.specialSet_isZarClosed Kb R) _)
    (h.trans hsub)
  refine ⟨R, fun p hp => ?_⟩
  obtain ⟨W, hW, hpW, hWX, hWH, hk⟩ := hR hp
  obtain ⟨dW, hdW⟩ := Optimal.varDim_irred_nat hW
  rw [hdW] at hk
  have hk' : max 1 (s + R.dim + 1 - G.n) ≤ dW := by exact_mod_cast hk
  refine ⟨W, hW, hpW, fun x hx => ⟨hWX hx, hWH hx⟩, ?_, ?_⟩
  · rw [hdW]; exact_mod_cast (show 1 ≤ dW by omega)
  · rw [hdW]; exact_mod_cast (show s + R.dim + 1 ≤ dW + G.n by omega)

/-- If `X` fails (i)_s, some polynomial vanishes on `X^{an,s}` but not on `X`. -/
theorem exists_poly_off (G : ProdModule Fq Kb) (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq)
    (X : Set (Fin G.n → Kb)) (hX : IsIrred X) (s : ℕ) (hA : ¬ AltI G X s) :
    ∃ g : MvPolynomial (Fin G.n) Kb, g ∈ MvPolynomial.vanishingIdeal Kb (anLocus G Kb s X) ∧
      g ∉ MvPolynomial.vanishingIdeal Kb X := by
  have hnot : ¬ X ⊆ anLocus G Kb s X := fun h => hA (altI_of_subset_anLocus G hP hT X hX s h)
  obtain ⟨p, hpX, hpA⟩ := Set.not_subset.mp hnot
  obtain ⟨I, hI⟩ := anLocus_closed_general G hP hT X hX s
  rw [hI, MvPolynomial.mem_zeroLocus_iff] at hpA
  push Not at hpA
  obtain ⟨g, hgI, hgp⟩ := hpA
  refine ⟨g, ?_, fun hg => hgp (MvPolynomial.mem_vanishingIdeal_iff.mp hg p hpX)⟩
  rw [hI]
  exact MvPolynomial.mem_vanishingIdeal_iff.mpr fun x hx =>
    (MvPolynomial.mem_zeroLocus_iff.mp hx) g hgI

/-! ## `ι(Ψ)` has rank `s` for `Ψ ∈ Reg_S` -/

section Rank

variable (G : ProdModule Fq Kb) {Ki : Type z} [NormedField Ki] [IsUltrametricDist Ki]
  [Algebra (RatFunc Fq) Ki] [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

set_option synthInstance.maxHeartbeats 400000 in
/-- `ι : E_{λ,∞} → C_∞` is a ring homomorphism (the extension by continuity of the isometric
embedding `E_λ ⊆ k̄ ⊆ C_∞`, `BHIso.norm_algebraMap_eq_absE_proof`). -/
theorem iotaE_ringHom (lam : Fin G.cd.ℓ) :
    ∃ φ : Einf G lam →+* Ki, ∀ x, φ x = iotaE G Ki lam x := by
  have : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  have : FiniteDimensional (RatFunc Fq) (endField (G.cd.ψ lam)) :=
    endField_finiteDimensional_rel (G.cd.ψ lam) (G.cd.ψ_s lam)
  set v := absEAbv G lam
  let f0 : WithAbs v →+* Ki := (algebraMap Kb Ki).comp
    ((IntermediateField.val (G.E lam)).toRingHom.comp (WithAbs.equiv v).toRingHom)
  have hf0 : ∀ a : WithAbs v, f0 a = algebraMap Kb Ki ((WithAbs.ofAbs a : G.E lam) : Kb) :=
    fun a => rfl
  have hnorm : ∀ a : WithAbs v, ‖f0 a‖ = ‖a‖ := fun a => by
    rw [hf0, WithAbs.norm_eq_apply_ofAbs]
    exact BHIso.norm_algebraMap_eq_absE_proof (G.cd.ψ lam) (G.cd.ψ_s lam) _ (WithAbs.ofAbs a).2
  have hcont : Continuous f0 := (AddMonoidHomClass.isometry_of_norm f0 hnorm).continuous
  exact ⟨(UniformSpace.Completion.extensionHom f0 hcont).comp
    AbsoluteValue.Completion.toCompletion, fun x => rfl⟩

/-- **`ι(Ψ)` has rank `s`** for `Ψ ∈ Reg_S`: in each block an `s_λ × s_λ` minor of `Ψ_λ` is a unit,
`ι` is a ring embedding, and the blocks have disjoint supports. -/
theorem linIndep_iotaRow_of_isReg {S : Fin G.cd.ℓ → ℕ} (Ψ : BMat G G.cd.cls S)
    (hΨ : IsReg G Ψ) :
    LinearIndependent Ki (fun k : (Σ lam, Fin (S lam)) => iotaRow G Ki (Ψ k.1 k.2)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc ⟨lam, a⟩
  obtain ⟨φ, hφ⟩ := iotaE_ringHom G (Ki := Ki) lam
  obtain ⟨-, e, he⟩ := hΨ lam
  set M : Matrix (Fin (S lam)) (Fin (S lam)) (Einf G lam) := Matrix.of fun a b => Ψ lam a (e b)
    with hM
  have hdet : (φ.mapMatrix M).det ≠ 0 := by
    rw [← RingHom.map_det]
    refine (map_ne_zero φ).mpr fun h => ?_
    rw [hM, h, norm_zero] at he
    exact zero_ne_one he
  have hind := Matrix.linearIndependent_rows_of_det_ne_zero hdet
  rw [Fintype.linearIndependent_iff] at hind
  refine hind (fun a' => c ⟨lam, a'⟩) ?_ a
  funext b
  have h1 := congrFun hc (e b).1
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
  rw [Fintype.sum_sigma, Finset.sum_eq_single lam] at h1
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row,
      RingHom.mapMatrix_apply, Matrix.map_apply, hM, Matrix.of_apply, hφ]
    rw [← h1]
    refine Finset.sum_congr rfl fun a' _ => ?_
    congr 1
    unfold iotaRow
    rw [dif_pos (e b).2]
  · intro i _ hi
    refine Finset.sum_eq_zero fun a' _ => ?_
    unfold iotaRow
    rw [dif_neg (fun h => hi (h.symm.trans (e b).2)), mul_zero]
  · simp

end Rank

/-! ## Infinite fibres -/

section Fibre

/-- An infinite subset `S` of a closed polydisc meets `V(𝔓)` for a prime `𝔓` of the Tate algebra of
dimension `≥ 1` containing every restricted series vanishing on `S` (adapted from
`ZilberPinkCurves.DiffPos.exists_prime_of_infinite`, `Proofs/DiffPos.lean`: by pigeonhole some
minimal prime of `I(S)` lies below the evaluation ideals of two points of `S`, so it is not maximal). -/
theorem exists_prime_with_point {Ki : Type u} [NormedField Ki] [IsUltrametricDist Ki]
    [CompleteSpace Ki] [IsAlgClosed Ki] {m : ℕ} (r : ℝ) (hr : IsRadius Ki (fun _ : Fin m => r))
    (S : Set (Fin m → Ki)) (hS : ∀ s ∈ S, ∀ i, ‖s i‖ ≤ r) (hinf : S.Infinite) :
    ∃ 𝔓 : Ideal (polydiscRing Ki (fun _ : Fin m => r)), 𝔓.IsPrime ∧
      1 ≤ ringKrullDim (polydiscRing Ki (fun _ : Fin m => r) ⧸ 𝔓) ∧
      (∀ g : polydiscRing Ki (fun _ : Fin m => r),
        (∀ s ∈ S, evalPS (g : MvPowerSeries (Fin m) Ki) s = 0) → g ∈ 𝔓) ∧
      ∃ s₀ ∈ S, s₀ ∈ anZeroAt (0 : Fin m → Ki) (fun _ => r) 𝔓 := by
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
  have hker : ∀ s : S, ∃ 𝔓 ∈ J.minimalPrimes, 𝔓 ≤ RingHom.ker (ev s) := by
    intro s
    have hle : J ≤ RingHom.ker (ev s) := iInf_le (fun s => RingHom.ker (ev s)) s
    haveI : (RingHom.ker (ev s)).IsPrime := RingHom.ker_isPrime _
    exact Ideal.exists_minimalPrimes_le hle
  choose f hf1 hf2 using hker
  haveI : Infinite S := hinf.to_subtype
  haveI : Finite J.minimalPrimes := hfin.to_subtype
  obtain ⟨s, s', hne, hss'⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun s : S => (⟨f s, hf1 s⟩ : J.minimalPrimes))
  have hss : f s = f s' := congrArg Subtype.val hss'
  set 𝔓 := f s with h𝔓def
  have h𝔓min := hf1 s
  haveI h𝔓 : 𝔓.IsPrime := h𝔓min.1.1
  have hnm : ¬ 𝔓.IsMaximal := by
    intro hmax
    have e1 : 𝔓 = RingHom.ker (ev s) := hmax.eq_of_le (RingHom.ker_ne_top _) (hf2 s)
    have e2 : 𝔓 = RingHom.ker (ev s') := hmax.eq_of_le (RingHom.ker_ne_top _) (hss ▸ hf2 s')
    apply hne
    apply Subtype.ext
    ext i
    let P : MvPolynomial (Fin m) Ki := MvPolynomial.X i - MvPolynomial.C (s.1 i)
    have hP : (polyAt (0 : Fin m → Ki) (fun _ => r) P) ∈ RingHom.ker (ev s) := by
      rw [RingHom.mem_ker, hev, ← sub_zero s.1, evalPS_polyAt]
      simp [P]
    rw [← e1, e2, RingHom.mem_ker, hev, ← sub_zero s'.1, evalPS_polyAt] at hP
    simp [P] at hP
    exact (sub_eq_zero.mp hP).symm
  refine ⟨𝔓, h𝔓, ?_, fun g hg => h𝔓min.1.2 ((hJ g).2 hg), s.1, s.2, ?_, ?_⟩
  · obtain ⟨𝔪, h𝔪, h𝔓𝔪⟩ := Ideal.exists_le_maximal 𝔓 h𝔓.ne_top
    have hlt : 𝔓 < 𝔪 := lt_of_le_of_ne h𝔓𝔪 (fun h => hnm (h ▸ h𝔪))
    rw [ringKrullDim_quotient]
    refine Order.one_le_krullDim_iff.mpr ⟨⟨⟨𝔓, h𝔓⟩, ?_⟩, ⟨⟨𝔪, h𝔪.isPrime⟩, ?_⟩, ?_⟩
    · exact (PrimeSpectrum.mem_zeroLocus _ _).2 (le_refl _)
    · exact (PrimeSpectrum.mem_zeroLocus _ _).2 h𝔓𝔪
    · exact hlt
  · intro i; simpa using hSb s i
  · rintro _ ⟨g, hg, rfl⟩
    have := hf2 s hg
    rw [RingHom.mem_ker, hev] at this
    simpa using this

variable {Ki : Type u} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

/-- Ax-Schanuel dimension count (`ZilberPinkCurves.DiffPos.core_ineq`, `Proofs/DiffPos.lean`, copied
with the extra conclusion `e(V(𝔓)) ⊆ V'`; adapted from `ZilberPinkLowDim.Sec7PosFibres.posfibres_anomalous`,
keeping the dimension of the Zariski closure `Y'` of `Y = V(𝔓)` instead of the ambient flat). -/
theorem core_ineq' (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (G : ProdModule Fq Kb)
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
      b + R₁.dim ≤ y + v ∧
      G.expPt Ki '' anZeroAt (0 : Fin G.n → Ki) (fun _ => r) 𝔓 ⊆ V' := by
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
  obtain ⟨b, hbb⟩ := DiffPos.exists_nat_of_le_nat hb0 hb_le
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
    hYY', hY'lie, hY'aff, by omega, hsubV'⟩
/-- **The fibres of `ι(Ψ) ∘ L` are finite** on a chart off `X(C_∞)^{an,s}` (paper, proof of
`cor:posall`: a positive-dimensional analytic subset of a fibre lies in an affine space of dimension
`n - s`, so its image lies in `X^{an,s}` by [LD, Lemma 7.4]). Route of
`ZilberPinkCurves.DiffPos.fibre_finite`: an infinite fibre gives `𝔓` (`exists_prime_with_point`),
Ax-Schanuel (`core_ineq'`) makes the closure `V'` of `e(V(𝔓))` an `s`-anomalous subvariety of
`X(C_∞)`, through a point `e(L(z₀))` of the chart; then `g(e(L(z₀))) = 0`. -/
theorem fibre_finite_off (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (G : ProdModule Fq Kb)
    (X : Set (Fin G.n → Kb)) (hX : IsIrred X) (s : ℕ)
    (A : Set (Fin G.n → Kb)) (hAcl : IsZarClosed A) (hanA : anLocus G Kb s X ⊆ A)
    (g : MvPolynomial (Fin G.n) Kb) (hgA : g ∈ MvPolynomial.vanishingIdeal Kb A)
    {d : ℕ} (L : Fin G.n → MvPowerSeries (Fin d) Ki) (hL : LogChart G Ki X d L)
    (hLg : ∀ z ∈ unitBall Ki d, MvPolynomial.aeval (G.expPt Ki (fun i => evalPS (L i) z)) g ≠ 0)
    {ι : Type} [Fintype ι] (hcard : Fintype.card ι = s) (row : ι → Fin G.n → Ki)
    (hrank : LinearIndependent Ki row) (c : ι → Ki) :
    {z | z ∈ unitBall Ki d ∧ ∀ l, ∑ j, row l j * evalPS (L j) z = c l}.Finite := by
  classical
  by_contra hfin
  haveI : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  haveI : IsAlgClosed Ki := CinfField.algClosed (Fq := Fq)
  set F := {z | z ∈ unitBall Ki d ∧ ∀ l, ∑ j, row l j * evalPS (L j) z = c l} with hF
  have hinf : F.Infinite := hfin
  haveI : ∀ i : Fin d, Fact (0 < (fun _ : Fin d => (1 : ℝ)) i) := fun _ => ⟨one_pos⟩
  let Li : Fin G.n → MvPowerSeries.IsRestricted.subring (R := Ki) (fun _ : Fin d => (1 : ℝ)) :=
    fun i => ⟨L i, hL.1 i⟩
  let B : ℝ := ∑ i, ‖Li i‖
  obtain ⟨a, ha⟩ : ∃ a : Ki, B < ‖a‖ := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt B (DenisAxSchanuel.CinfField.one_lt_norm_theta
      (Fq := Fq) (K := Ki))
    exact ⟨DenisAxSchanuel.theta Fq Ki ^ k, by rwa [norm_pow]⟩
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => norm_nonneg _
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha; linarith
  set r := ‖a‖ with hr_def
  have hr : IsRadius Ki (fun _ : Fin G.n => r) := fun _ => ⟨a, ha0, rfl⟩
  have hbd : ∀ z ∈ F, ∀ i, ‖evalPS (L i) z‖ ≤ r := by
    intro z hz i
    have h1 := ZilberPinkLowDim.RigidFibreComp.norm_evalRestrictedHom_le (Ki := Ki) z
      (fun j => hz.1 j) (Li i)
    rw [ZilberPinkLowDim.RigidFibreComp.evalRestrictedHom_apply] at h1
    refine h1.trans ?_
    have : ‖Li i‖ ≤ B := Finset.single_le_sum (f := fun i => ‖Li i‖)
      (fun i _ => norm_nonneg _) (Finset.mem_univ i)
    exact (this.trans ha.le)
  let u : (Fin d → Ki) → (Fin G.n → Ki) := fun z i => evalPS (L i) z
  have hinjF : Set.InjOn u F := by
    intro a ha b hb hab
    exact hL.2.2.1 ha.1 hb.1 (congrArg (G.expPt Ki) hab)
  have hSinf : (u '' F).Infinite := hinf.image hinjF
  obtain ⟨𝔓, h𝔓, hdim, hvan, s₀, ⟨z₀, hz₀, rfl⟩, hs₀⟩ := exists_prime_with_point r hr (u '' F)
    (by rintro _ ⟨z, hz, rfl⟩ i; exact hbd z hz i) hSinf
  haveI := h𝔓
  have hfib' : ∀ v ∈ anZeroAt (0 : Fin G.n → Ki) (fun _ => r) 𝔓, ∀ l, ∑ j, row l j * v j = c l := by
    intro v hv l
    have hg := hvan (ZilberPinkLowDim.Rigid.polyAt (0 : Fin G.n → Ki) (fun _ => r)
      (∑ j, MvPolynomial.C (row l j) * MvPolynomial.X j - MvPolynomial.C (c l)))
      (by
        rintro _ ⟨z, hz, rfl⟩
        rw [← sub_zero (u z), ZilberPinkLowDim.Rigid.evalPS_polyAt]
        simp [hz.2 l, u])
    have h0 := hv.2 _ ⟨_, hg, rfl⟩
    rw [ZilberPinkLowDim.Rigid.evalPS_polyAt] at h0
    simpa [sub_eq_zero] using h0
  have hexp : ∀ v ∈ anZeroAt (0 : Fin G.n → Ki) (fun _ => r) 𝔓,
      G.expPt Ki v ∈ baseExt (Ki := Ki) X := by
    intro v hv
    rw [ZilberPinkLowDim.RigidBaseChange.mem_baseExt_iff]
    intro f hf
    have hg' := hvan (ZilberPinkLowDim.Sec7PosFibres.expAt G (0 : Fin G.n → Ki) (fun _ => r)
      (MvPolynomial.map (algebraMap Kb Ki) f)) (by
        rintro _ ⟨z, hz, rfl⟩
        rw [← sub_zero (u z), ZilberPinkLowDim.Sec7PosFibres.evalPS_expAt,
          MvPolynomial.aeval_map_algebraMap]
        have hmem : G.expPt Ki (u z) ∈ (baseExt (Ki := Ki) X) := hL.2.1 z hz.1
        exact (ZilberPinkLowDim.RigidBaseChange.mem_baseExt_iff _ _).1 hmem f hf)
    have h0 := hv.2 _ ⟨_, hg', rfl⟩
    rw [ZilberPinkLowDim.Sec7PosFibres.evalPS_expAt,
      MvPolynomial.aeval_map_algebraMap] at h0
    exact h0
  obtain ⟨a₀, R₁, V', Y', b, y, v, hb1, ha₀, hV'irr, hv, hV'V, hV'H, hY'irr, hy, hYY', hY'lie,
    hY'aff, hineq, hexpV'⟩ := core_ineq' hP hT G X r hr 𝔓 _ rfl hdim row c hfib' hexp
  obtain ⟨⟨hSsub, -⟩, hSdim⟩ := lieSet_isConnAlgSubgroup_proof G (C := Ki) R₁
  have hyR : y ≤ R₁.dim := by
    have := varDim_mono hY'lie
    rw [hy, varDim_transl, hSdim] at this
    exact_mod_cast this
  -- the affine space `ker ι(Ψ)` has dimension `n - s`
  let M : Matrix ι (Fin G.n) Ki := Matrix.of fun l j => row l j
  let Φ : (Fin G.n → Ki) →ₗ[Ki] (ι → Ki) := Matrix.mulVecLin M
  have hrk : Module.finrank Ki (LinearMap.range Φ) = Fintype.card ι := by
    have : M.rank = Module.finrank Ki (LinearMap.range Φ) := rfl
    rw [← this, Matrix.rank_eq_finrank_span_row]
    exact finrank_span_eq_card (by exact hrank)
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
  have hYker : Y' ⊆ transl a₀ (LinearMap.ker Φ : Set (Fin G.n → Ki)) := by
    intro w hw
    refine ⟨w - a₀, ?_, by simp⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    funext l
    have h1 := hY'aff hw l
    have h0 := hfib' a₀ ha₀ l
    simp only [Φ, M, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.zero_apply]
    rw [h1, h0, sub_self]
  have hyk : y ≤ Module.finrank Ki (LinearMap.ker Φ) := by
    have := varDim_mono hYker
    rw [hy, varDim_transl, ZilberPinkLowDim.Sec7ALProof.varDim_submodule] at this
    exact_mod_cast this
  -- `V'` is `s`-anomalous
  have hanom : IsAnomalous G Ki s V' := by
    refine ⟨hV'irr, G.expPt Ki a₀, R₁, hV'H, ?_, ?_⟩
    · rw [hv]; exact_mod_cast (show 1 ≤ v by omega)
    · rw [hv]; exact_mod_cast (show s + R₁.dim + 1 ≤ v + G.n by omega)
  have hpt : G.expPt Ki (u z₀) ∈ anLocus G Ki s (baseExt (Ki := Ki) X) :=
    ⟨V', hanom, hV'V, hexpV' ⟨u z₀, hs₀, rfl⟩⟩
  have hA := ZilberPinkLowDim.RigidBaseChange.anLocus_baseExt_subset_proof (Ki := Ki) hP hT G X hX
    s A hAcl hanA hpt
  exact hLg z₀ hz₀.1 ((ZilberPinkLowDim.RigidBaseChange.mem_baseExt_iff _ _).1 hA g hgA)

end Fibre

end

end ZilberPinkCurves.PosAll

namespace ZilberPinkCurves

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5 ZilberPinkLowDim.Rigid ZilberPinkLowDim.OptimalProofs Filter in
/-- **`cor:posall`** from `prop:pos`. The chart and the counting take place in `C_∞ = Cinf Fq`,
with `k̄ ⊆ C_∞` by `IsAlgClosed.lift`. -/
theorem posall_of_deps {Fq : Type w} [Field Fq] [Fintype Fq] {Kb : Type v} [Field Kb]
    [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (hpos : PosStmt.{v, w, w} Fq Kb) : PosallStmt Fq Kb := by
  classical
  intro G hP hT hG hmax X hX hd s
  by_cases hA : AltI G X s
  · exact Or.inl hA
  right
  intro S hS Ψ hΨ
  obtain ⟨g, hgA, hgX⟩ := PosAll.exists_poly_off G hP hT X hX s hA
  haveI : IsAlgClosed (Cinf Fq) := CinfField.algClosed (Fq := Fq)
  haveI : IsUltrametricDist (Cinf Fq) := CinfField.isUltrametricDist Fq
  let σ : Kb →ₐ[RatFunc Fq] Cinf Fq := IsAlgClosed.lift
  letI : Algebra Kb (Cinf Fq) := σ.toRingHom.toAlgebra
  haveI : IsScalarTower (RatFunc Fq) Kb (Cinf Fq) :=
    IsScalarTower.of_algebraMap_eq fun r => (σ.commutes r).symm
  obtain ⟨k, hk⟩ := Optimal.varDim_irred_nat hX
  have hvd : vdim X = k := by unfold vdim; rw [hk]; rfl
  have hk1 : 1 ≤ k := by rw [hk] at hd; exact_mod_cast hd
  obtain ⟨L, hL, hLg⟩ := exists_logChart_avoid G (Ki := Cinf Fq) X hX k hvd g hgX
  have hcardS : Fintype.card (Σ lam, Fin (S lam)) = s := by
    rw [Fintype.card_sigma]; simpa using hS.1
  let e : (Σ lam, Fin (S lam)) ≃ Fin s := Fintype.equivFinOfCardEq hcardS
  have hPw : H_Pink.{w} Fq := ZilberPink.Infra.H_Pink_univ hP
  have hTw : H_Tate.{w} Fq := ZilberPink.Infra.H_Tate_univ hT
  have hrank := (PosAll.linIndep_iotaRow_of_isReg G (Ki := Cinf Fq) Ψ hΨ).comp e.symm
    e.symm.injective
  have hfib : ∀ c : Fin s → Cinf Fq, {z | z ∈ unitBall (Cinf Fq) k ∧
      ∀ kk, ∑ j : G.Idx (e.symm kk).1, iotaE G (Cinf Fq) (e.symm kk).1
        (Ψ (e.symm kk).1 (e.symm kk).2 j) * evalPS (L j.1) z = c kk}.Finite := by
    intro c
    refine (PosAll.fibre_finite_off hPw hTw G X hX s _ (anLocus_closed_general G hP hT X hX s)
      subset_rfl g hgA L hL hLg (Fintype.card_fin s) _ hrank c).subset ?_
    rintro z ⟨hz, hz'⟩
    refine ⟨hz, fun l => ?_⟩
    rw [Function.comp_apply, DiffPos.sum_iotaRow]
    exact hz' l
  obtain ⟨I, hI, hpos'⟩ := hpos G hG hmax X hX k hvd hk1 (fun kk => (e.symm kk).1)
    (fun kk => Ψ (e.symm kk).1 (e.symm kk).2) L hL hfib
  set J : Finset (Σ lam, Fin (S lam)) := I.map e.symm.toEmbedding with hJdef
  have hJ : J.card = vdim X := by simp [J, hI, hvd]
  have hbdd : BddAbove (Set.range fun J : {J : Finset (Σ lam, Fin (S lam)) // J.card = vdim X} =>
      deltaExt G G.cd.cls X (ι := J.1) (fun j => j.1.1) (fun j => Ψ j.1.1 j.1.2)) :=
    (Set.finite_range _).bddAbove
  refine lt_of_lt_of_le ?_ (le_ciSup hbdd ⟨J, hJ⟩)
  let e1 : J ≃ I := Equiv.subtypeEquiv e (fun a => by simp [J, Finset.mem_map_equiv])
  rw [DiffPos.deltaExt_reindex G hmax X hX (ι := J) (ι' := I) (by simp [hI, hvd]) e1
    (fun kk => (e.symm kk.1).1) (fun kk => Ψ (e.symm kk.1).1 (e.symm kk.1).2)
    (fun j => j.1.1) (fun j => Ψ j.1.1 j.1.2) (fun i => by simp [e1])
    (fun i => by
      have h : e.symm (e1 i).1 = i.1 := by simp [e1]
      rw [h])]
  exact hpos'


open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5 in
/-- **`cor:offan`(a)**: [LD, Theorem 5.7] (`Headline.bhpos_holds`) with `cor:posall`; the condition
`codim ⟨x⟩ ≥ s` is `s ≤ s(x)` since `dim ⟨x⟩ + s(x) = n` ([LD, Lemma 3.1(e)]). -/
theorem offan_a_of_deps {Fq : Type w} [Field Fq] [Fintype Fq] {Kb : Type v} [Field Kb]
    [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (hpa : PosallStmt Fq Kb) : OffanAStmt Fq Kb := by
  intro G hP hT hSiu hG hmax X hX s
  obtain ⟨B, hB⟩ := Headline.bhpos_holds G hSiu hP hT hG hmax X hX s
    (fun Y hY _ hY1 => hpa G hP hT hG hmax Y hY hY1 s)
  refine ⟨B, fun x hx hxs => hB x hx ?_⟩
  have h := (PointClosureProof.normalized_point_closure_proof G hP hT hG hmax x).2.1
  omega

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5 in
/-- **`cor:offan`(b)**: for each `s ≤ n`, either `s < dim X` and `X^{an,s} = X` (`(i)_s` with
`H = G'`), or `X^{an,s} = X`, or (a) bounds the heights and [LD, Theorem 8.1]
(`Headline.counting_of_deps` with `galois_holds`, `rigid_holds`) gives finiteness. -/
theorem offan_b_of_deps {Fq : Type w} [Field Fq] [Fintype Fq] {Kb : Type v} [Field Kb]
    [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (hpa : PosallStmt Fq Kb) : OffanBStmt.{v, w, z} Fq Kb := by
  classical
  intro G Ki _ _ _ _ _ _ hP hT hSiu hPR hBG hBK hG hmax X hX
  have hcount : Headline.CountingStmt Fq Kb Ki := Headline.counting_of_deps
    Headline.goodFieldHyp_holds Headline.galois_holds Headline.rigid_holds
    Headline.anLocusClosed_holds
  by_cases hU : X = Set.univ
  · subst hU
    exact (Headline.optimalPoints_univ_finite G).subset fun x hx => hx.1
  have hmemX : ∀ x ∈ optimalPoints G Kb X, x ∈ X := fun x hx => hx.2.1 (Set.mem_singleton x)
  obtain ⟨d, hd⟩ := Optimal.varDim_irred_nat hX
  rcases Nat.eq_zero_or_pos d with h0 | hd1
  · obtain ⟨p, rfl⟩ := DiffPos.eq_singleton_gen hX (by rw [hd, h0]; simp)
    exact (Set.finite_singleton p).subset fun x hx => hmemX x hx.1
  have hvd : vdim X = d := by unfold vdim; rw [hd]; rfl
  refine (Set.Finite.biUnion (Finset.range (G.n + 1)).finite_toSet
    (t := fun s => {x | x ∈ optimalPoints G Kb X ∧ x ∉ anLocus G Kb s X ∧
      specialDim G Kb {x} + s ≤ G.n}) fun s _ => ?_).subset ?_
  · by_cases hds : d ≤ s
    · by_cases han : anLocus G Kb s X = X
      · exact Set.finite_empty.subset fun x hx => hx.2.1 (by rw [han]; exact hmemX x hx.1)
      · obtain ⟨B, hB⟩ := offan_a_of_deps hpa G hP hT hSiu hG hmax X hX s
        exact hcount G hP hT hPR hBG hBK hG hmax X hX hU d hd hd1 s hds han
          ⟨B, fun x hxo hxa hxs => hB x ⟨hmemX x hxo, hxa⟩ hxs⟩
    · refine Set.finite_empty.subset fun x hx => hx.2.1 ?_
      exact Sec5BHPos.mem_anLocus_of_altIWith G
        (Sec5BHPos.altIWith_lieAll G hX (by omega)) (hmemX x hx.1)
  · intro x ⟨hxo, hxa⟩
    have hle := Headline.specialDim_le_n G (C := Kb) {x}
    refine Set.mem_biUnion (x := G.n - specialDim G Kb {x}) (by simp) ⟨hxo, hxa, by omega⟩

end ZilberPinkCurves
