module

public import DrinfeldZilberPinkLowDim.Proofs.Sec7CountIncid
public import DrinfeldZilberPinkLowDim.Proofs.Sec7Rigid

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
# The count of [LD, Theorem 7.11] for charts with finite incidence fibres

Copies (adapted from `ZilberPinkLowDim.Sec7FibreCard.fibre_card_proof`,
`ZilberPinkLowDim.Sec7Proofs.strata_local`, `strata_assembled`, `count_incid_chart`,
`count_incid_proof`, files `Proofs/Sec7FibreCard.lean`, `Proofs/Sec7Strata.lean`,
`Proofs/Sec7CountIncid.lean` of `ZilberPinkLowDim`) in which the only use of the hypothesis
`anLocus G Kb s V ⊆ A`, namely `lem:truncation`(a) (`truncation_a_proof`: the fibres of the Laurent
pieces are finite), is replaced by a hypothesis `hfin` that the incidence fibres of the chart are
finite (the Laurent-piece fibres are subsets of them). Used for `prop:bh` (`Proofs/BH.lean`).
-/

universe u v w

namespace ZilberPinkCurves.BHCount

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Rigid

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

variable (G : ProdModule Fq Kb)
variable {Ki : Type u} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] [IsUltrametricDist Ki]
  [CinfField Fq Ki] [IsScalarTower (RatFunc Fq) Kb Ki] in
/-- The fibre of a Laurent piece lies in the incidence fibre. -/
theorem lp_sub_fib (ch : Chart G) (P : PeriodData G Ki) (V : Set (Fin G.n → Kb)) (R : ℝ)
    (g : MvPolynomial (Fin G.n) Kb) (δ : ℝ) (y : ch.PIdx → Ki) :
    {z : Fin G.n → Ki | pairPt ch y z ∈ laurentPiece ch P V R g δ} ⊆ incidFibre ch P V R y :=
  fun _ hz => hz.1

section FibreCard

open ZilberPinkLowDim.Sec7FibreCard

/-- Adapted from `ZilberPinkLowDim.Sec7FibreCard.fibre_card_proof` (`Proofs/Sec7FibreCard.lean`):
`truncation_a_proof` replaced by `hfin`. -/
theorem fibre_card_fin (V : Set (Fin G.n → Kb)) {l : ℕ}
    (g : Fin l → MvPolynomial (Fin G.n) Kb) (P : PeriodData G Ki)
    (R : ℝ) (hR : 0 < R) (δ₀ : ℝ) (hδ₀ : 0 < δ₀) (cM : ℝ) (ch : Chart G)
    (hfin : ∀ (R : ℝ) (y : ch.PIdx → Ki), (incidFibre ch P V R y).Finite) :
    ∃ c₁ : ℕ, ∀ M₀ : ch.MIdx → RatFunc Fq, (∀ b, ‖algebraMap (RatFunc Fq) Ki (M₀ b)‖ ≤ cM) →
      ∀ (u : ch.UIdx → RatFunc Fq) (j : Fin l),
        {z : Fin G.n → Ki | pairPt ch (ch.ptK (Sum.elim M₀ u)) z ∈
            laurentPiece ch P V R (g j) δ₀}.Finite ∧
        {z : Fin G.n → Ki | pairPt ch (ch.ptK (Sum.elim M₀ u)) z ∈
            laurentPiece ch P V R (g j) δ₀}.ncard ≤ c₁ := by
  -- `R ≤ R' ∈ |k^×|`, `δ₀ ≥ δ₁ ∈ |k^×|`
  obtain ⟨r, hr0, hrR⟩ := exists_k_norm_ge (Fq := Fq) (Ki := Ki) R
  obtain ⟨c, hc0, hcδ⟩ := exists_k_norm_le (Fq := Fq) (Ki := Ki) hδ₀
  set R' := ‖algebraMap (RatFunc Fq) Ki r‖ with hR'
  set δ₁ := ‖algebraMap (RatFunc Fq) Ki c‖ with hδ₁
  have hR'k : ∃ r' : Ki, r' ≠ 0 ∧ ‖r'‖ = R' := ⟨_, (map_ne_zero _).mpr hr0, rfl⟩
  have hδ₁pos : 0 < δ₁ := norm_pos_iff.mpr ((map_ne_zero _).mpr hc0)
  -- the polydisc `Π`
  obtain ⟨ρ, hρk, hρ⟩ := param_bound G P ch V R cM
  set eP := Fintype.equivFin ch.PIdx with heP
  have hsub : ∀ (y : ch.PIdx → Ki) (j : Fin l),
      {z : Fin G.n → Ki | pairPt ch y z ∈ laurentPiece ch P V R (g j) δ₀} ⊆
        {z : Fin G.n → Ki | pairPt ch y z ∈ laurentPiece ch P V R' (g j) δ₁} :=
    fun y j z hz => Sec7FibreCard.laurentPiece_mono G ch P V hrR hcδ (g j) hz
  -- per piece
  have hpiece : ∀ j : Fin l, ∃ c₁ : ℕ, ∀ M₀ : ch.MIdx → RatFunc Fq,
      (∀ b, ‖algebraMap (RatFunc Fq) Ki (M₀ b)‖ ≤ cM) → ∀ u : ch.UIdx → RatFunc Fq,
        {z : Fin G.n → Ki | pairPt ch (ch.ptK (Sum.elim M₀ u)) z ∈
            laurentPiece ch P V R (g j) δ₀}.Finite ∧
        {z : Fin G.n → Ki | pairPt ch (ch.ptK (Sum.elim M₀ u)) z ∈
            laurentPiece ch P V R (g j) δ₀}.ncard ≤ c₁ := by
    intro j
    obtain ⟨Fs, ι, hι⟩ := laurent_mixed G P ch V R' ⟨r, hr0, rfl⟩ (g j) δ₁ ⟨c, hc0, rfl⟩
    have hfibre : ∀ y : Fin (Fintype.card ch.PIdx) → Ki,
        {z' : Fin (G.n + 1) → Ki | (∀ i, ‖z' i‖ ≤ 1) ∧ ∀ F ∈ Fs, evalMixed F y z' = 0} =
          ι (y ∘ eP) '' {z | pairPt ch (y ∘ eP) z ∈ laurentPiece ch P V R' (g j) δ₁} := by
      intro y
      rw [(hι (y ∘ eP)).2]
      have : (y ∘ eP) ∘ (Fintype.equivFin ch.PIdx).symm = y := by
        funext i
        simp [heP]
      rw [this]
    have hfin : ∀ y₀ : Fin (Fintype.card ch.PIdx) → Ki,
        y₀ ∈ polydisc (fun i => algebraMap (RatFunc Fq) Ki ((0 : Fin (Fintype.card ch.PIdx) → RatFunc Fq) i))
          (fun _ => ρ) → (∀ i, y₀ i ∈ kinf Fq Ki) →
        {z : Fin (G.n + 1) → Ki | (∀ i, ‖z i‖ ≤ 1) ∧ ∀ F ∈ Fs, evalMixed F y₀ z = 0}.Finite := by
      intro y₀ _ _
      rw [hfibre]
      exact ((hfin R' (y₀ ∘ eP)).subset (lp_sub_fib G ch P V R' (g j) δ₁ _)).image _
    obtain ⟨c₁, hc₁⟩ := finitepres_fibreBd (Fq := Fq) (Ki := Ki)
      (0 : Fin (Fintype.card ch.PIdx) → RatFunc Fq) (fun _ => ρ) (fun _ => hρk) Fs hfin
    refine ⟨c₁, fun M₀ hM₀ u => ?_⟩
    set y : ch.PIdx → Ki := ch.ptK (Sum.elim M₀ u) with hy
    set Zf := {z : Fin G.n → Ki | pairPt ch y z ∈ laurentPiece ch P V R (g j) δ₀} with hZf
    rcases Set.eq_empty_or_nonempty Zf with hE | ⟨z₀, hz₀⟩
    · rw [hE]
      simp
    -- the parameter point lies in `Π` and is a `k_∞`-point
    have hy₀ : y ∘ eP.symm ∈ polydisc
        (fun i => algebraMap (RatFunc Fq) Ki ((0 : Fin (Fintype.card ch.PIdx) → RatFunc Fq) i)) (fun _ => ρ) := by
      intro i
      simp only [Pi.zero_apply, map_zero, sub_zero, Function.comp_apply]
      exact hρ M₀ u z₀ hM₀ hz₀.1 _
    have hyk : ∀ i, (y ∘ eP.symm) i ∈ kinf Fq Ki := fun i =>
      Subfield.le_topologicalClosure _ (RingHom.mem_fieldRange.mpr ⟨_, rfl⟩)
    obtain ⟨hmfin, hmcard⟩ := hc₁ _ hy₀ hyk
    have hmix := hfibre (y ∘ eP.symm)
    have hyy : (y ∘ eP.symm) ∘ eP = y := by
      funext i
      simp
    rw [hyy] at hmix
    set Z' := {z : Fin G.n → Ki | pairPt ch y z ∈ laurentPiece ch P V R' (g j) δ₁} with hZ'
    have hinj := (hι y).1
    have hZ'fin : Z'.Finite := by
      refine Set.Finite.of_finite_image ?_ hinj
      rw [← hmix]
      exact hmfin
    have hZ'card : Z'.ncard ≤ c₁ := by
      rw [← hinj.ncard_image, ← hmix]
      exact hmcard
    exact ⟨hZ'fin.subset (hsub y j), (Set.ncard_le_ncard (hsub y j) hZ'fin).trans hZ'card⟩
  choose cf hcf using hpiece
  refine ⟨Finset.univ.sup cf, fun M₀ hM₀ u j => ?_⟩
  obtain ⟨h1, h2⟩ := hcf j M₀ hM₀ u
  exact ⟨h1, h2.trans (Finset.le_sup (f := cf) (Finset.mem_univ j))⟩


end FibreCard

section Strata

open ZilberPinkLowDim.Sec7Proofs

/-- **The strata over one ball** (proved from the helpers above; the manuscript's construction before
`lem:dominance`, on one ball of `thm:finitepres`). Every `k_∞`-point `y₀` of the parameter space
lies in a ball `U = B(c, η)`, `c ∈ k^{PIdx}`, `η ∈ |k^×|`, with finitely many strata
`𝒮_i = anSetAt c η (Hs i)` (restricted equations over a finite extension of `k_∞`) and pieces
`X_i ⊆ X` of the Laurent piece `X` lying over `𝒮_i`, such that every point `(y, z) ∈ X` over a
`k_∞`-point `y ∈ U` lies in some `X_i` at which the hypotheses of `lem:dominance` hold.

Proof. `X` is Zariski closed in `B × B_R × {|w| ≤ δ₀⁻¹}` with the auxiliary coordinate `w`,
`w g_j(e(z)) = 1`, and the fibre over `y₀` is finite (`truncation_a_proof`), so the local step of
`thm:finitepres` (`Sec7FinitePres.local_finite`, with `imageAn_of_finite`) gives a ball `U ∋ y₀`
with `X_U → U` finite and `p(X_U)` analytic. Put `𝒮_0 = p(X_U)`, `X^{(i)} = X_U ∩ p⁻¹(𝒮_i)` and
`𝒮_{i+1} = Sing(𝒮_i) ∪ ⋃ p(C)` (`C` a component of `X^{(i)}` with `p(C)` not a component of
`𝒮_i`); the chain terminates by Noetherianity (`Infra/RigidNoether.lean`), and `X_i = X^{(i)}`.
At `y ∈ 𝒮_i ∖ 𝒮_{i+1}`, `𝒮_i` is smooth of some dimension `s'` (`IsSmoothAt`, Jacobian criterion),
every germ component of `X_i` at `(y, z)` lies on a component `C` with `p(C)` the component of
`𝒮_i` through `y`, of dimension `s'` (equidimensionality of excellent local rings,
`Infra/RigidEquidim.lean`), and the germ of `X_U → U` at `(y, z)` is finite.

Lean proof (opus-zpl-s7s): `laurent_model` for `r = θ^a` with `q^a ≥ R` and `c_δ` with
`|c_δ| = δ₀`; finite model fibres over every point from `truncation_a_proof` (radius `q^a`);
`local_finite` on a `k`-rational polydisc about `y₀` gives the ball `U` with `FinAt`;
`strata_of_finAt` gives the strata; at a point `(y, z)`, `model_germ_transfer` and
`germ_transfer_alg` move the germ data to the Laurent piece of radius `q^a`, and
`germIdeal_inter_eq` to radius `R`. -/
theorem strata_local_fin (V : Set (Fin G.n → Kb)) {l : ℕ}
    (g : Fin l → MvPolynomial (Fin G.n) Kb) (P : PeriodData G Ki)
    (R : ℝ) (hR : 0 < R) (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (hδ₀k : ∃ c : RatFunc Fq, c ≠ 0 ∧ ‖algebraMap (RatFunc Fq) Ki c‖ = δ₀)
    (ch : Chart G)
    (hfin : ∀ (R : ℝ) (y : ch.PIdx → Ki), (incidFibre ch P V R y).Finite) (j : Fin l) (y₀ : ch.PIdx → Ki)
    (hy₀ : ∀ a, y₀ a ∈ kinf Fq Ki) :
    ∃ (c : ch.PIdx → RatFunc Fq) (η : ℝ),
      (∃ e : RatFunc Fq, e ≠ 0 ∧ ‖algebraMap (RatFunc Fq) Ki e‖ = η) ∧
      y₀ ∈ polydisc (ch.ptK c) (fun _ => η) ∧
      ∃ (J : ℕ) (Hs : Fin J → Finset (MvPowerSeries ch.PIdx Ki))
        (X : Fin J → Set (ch.PIdx ⊕ Fin G.n → Ki)),
        (∀ i, (∀ h ∈ Hs i, MvPowerSeries.IsRestricted (fun _ => η) h) ∧
          IsOverFiniteKinf Fq Ki (coeffSet (Hs i : Set (MvPowerSeries ch.PIdx Ki)))) ∧
        (∀ i, X i ⊆ laurentPiece ch P V R (g j) δ₀ ∧
          ∀ w ∈ X i, (fun a => w (Sum.inl a)) ∈
            anSetAt (ch.ptK c) (fun _ => η) (Hs i : Set (MvPowerSeries ch.PIdx Ki))) ∧
        ∀ (y : ch.PIdx → Ki) (z : Fin G.n → Ki), (∀ a, y a ∈ kinf Fq Ki) →
          y ∈ polydisc (ch.ptK c) (fun _ => η) →
          pairPt ch y z ∈ laurentPiece ch P V R (g j) δ₀ →
          ∃ i, pairPt ch y z ∈ X i ∧ ∃ s' : ℕ,
            IsSmoothAt (anSetAt (ch.ptK c) (fun _ => η)
              (Hs i : Set (MvPowerSeries ch.PIdx Ki))) y s' ∧
            germIdeal (pairPt ch y z) (X i) ≠ ⊤ ∧
            ∀ 𝔮 ∈ (germIdeal (pairPt ch y z) (X i)).minimalPrimes,
              germDim 𝔮 = s' ∧
              ∃ h : germIdeal y (anSetAt (ch.ptK c) (fun _ => η)
                  (Hs i : Set (MvPowerSeries ch.PIdx Ki))) ≤
                  𝔮.comap (renameConv (K := Ki)
                    (Function.Embedding.inl (α := ch.PIdx) (β := Fin G.n))),
                (Ideal.quotientMap 𝔮 (renameConv (K := Ki)
                  (Function.Embedding.inl (α := ch.PIdx) (β := Fin G.n))) h).Finite := by
  classical
  have hq : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
  have hθ : ‖algebraMap (RatFunc Fq) Ki RatFunc.X‖ = Fintype.card Fq :=
    CinfField.norm_theta (Fq := Fq) (K := Ki)
  -- the radius `R' = q^a ≥ R` (in `|k^×|`) of the mixed model
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt R hq
  set rr : RatFunc Fq := RatFunc.X ^ a with hrr
  have hrr0 : rr ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have hrrK : algebraMap (RatFunc Fq) Ki rr ≠ 0 := (map_ne_zero _).mpr hrr0
  set R' : ℝ := ‖algebraMap (RatFunc Fq) Ki rr‖ with hR'
  have hRR' : R ≤ R' := by
    rw [hR', hrr, map_pow, norm_pow, hθ]
    exact ha.le
  obtain ⟨cδ, hcδ, rfl⟩ := hδ₀k
  have hcδK : algebraMap (RatFunc Fq) Ki cδ ≠ 0 := (map_ne_zero _).mpr hcδ
  obtain ⟨Fs, hFs, hiff⟩ := laurent_model G V P ch (g j) rr cδ hrr0 hcδ
  set e : ch.PIdx ≃ Fin (Fintype.card ch.PIdx) := Fintype.equivFin _ with he
  set Fs' := Fs.map ⟨MvPolynomial.rename e, MvPolynomial.rename_injective _ e.injective⟩ with hFs'
  -- (b): the fibres of the model are finite (`lem:truncation`(a) for the radius `R'`)
  have hfib : ∀ y' : Fin (Fintype.card ch.PIdx) → Ki,
      {v : Fin (G.n + 1) → Ki | (∀ i, ‖v i‖ ≤ 1) ∧ ∀ F ∈ Fs', evalMixed F y' v = 0}.Finite := by
    intro y'
    have hfin := (hfin R' (fun a => y' (e a))).subset (lp_sub_fib G ch P V R' (g j) ‖algebraMap (RatFunc Fq) Ki cδ‖ _)
    refine (hfin.image fun z => Fin.snoc (α := fun _ => Ki)
      (fun i => (algebraMap (RatFunc Fq) Ki rr)⁻¹ * z i)
      (algebraMap (RatFunc Fq) Ki cδ / evalKb (g j) (G.expPt Ki z))).subset ?_
    rintro v ⟨hv1, hv2⟩
    have hmem : (Sum.elim (fun a => y' (e a)) v : ch.PIdx ⊕ Fin (G.n + 1) → Ki) ∈
        modelZero Fs := by
      refine ⟨hv1, fun F hF => ?_⟩
      have := hv2 _ (Finset.mem_map_of_mem _ hF)
      rwa [Function.Embedding.coeFn_mk, evalMixed_rename] at this
    obtain ⟨h1, h2⟩ := (hiff _).mp hmem
    simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2
    refine ⟨_, h1, ?_⟩
    funext k
    refine Fin.lastCases ?_ (fun i => ?_) k
    · dsimp only
      rw [Fin.snoc_last, h2]
    · dsimp only
      rw [Fin.snoc_castSucc, inv_mul_cancel_left₀ hrrK]
  -- a `k`-rational polydisc `D_0` around `y₀`, and the ball of `local_finite`
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt (∑ a, ‖y₀ a‖) hq
  set ρ₀ : Fin (Fintype.card ch.PIdx) → ℝ :=
    fun _ => ‖algebraMap (RatFunc Fq) Ki (RatFunc.X ^ b)‖ with hρ₀
  have hρ₀k : IsKRadius Fq Ki ρ₀ := fun _ => ⟨_, pow_ne_zero _ RatFunc.X_ne_zero, rfl⟩
  have hy₀' : (fun i => y₀ (e.symm i)) ∈
      polydisc (fun i => algebraMap (RatFunc Fq) Ki ((0 : Fin _ → RatFunc Fq) i)) ρ₀ := by
    intro i
    simp only [Pi.zero_apply, map_zero, sub_zero, hρ₀, map_pow, norm_pow, hθ]
    exact (Finset.single_le_sum (f := fun a => ‖y₀ a‖) (fun a _ => norm_nonneg (y₀ a))
      (Finset.mem_univ _)).trans hb.le
  obtain ⟨U, hUok, hy₀U, hUfin⟩ := Sec7FinitePres.local_finite 0 ρ₀ hρ₀k Fs'
    (fun y' _ _ => hfib y') _ hy₀' (fun i => hy₀ _)
  set c : ch.PIdx → RatFunc Fq := fun a => U.1 (e a) with hc
  set η : ℝ := U.2 with hη
  have hUfin' : Sec7FinitePres.FinAt Fq Ki Fs' (fun i => c (e.symm i), η) := by
    have : ((fun i => c (e.symm i), η) : (Fin _ → RatFunc Fq) × ℝ) = U := by
      ext i
      · simp [hc]
      · rfl
    rw [this]
    exact hUfin
  -- (c): the strata of the model over the ball
  obtain ⟨J, Hs, hHs, hstrat⟩ := strata_of_finAt Fs hFs e c η hUok.1 hUfin'
  refine ⟨c, η, hUok.1, fun a => by
    have := hy₀U (e a)
    simp only [Equiv.symm_apply_apply] at this
    exact this, J, Hs,
    fun i => {w | w ∈ laurentPiece ch P V R (g j) ‖algebraMap (RatFunc Fq) Ki cδ‖ ∧
      (fun a => w (Sum.inl a)) ∈ anSetAt (ch.ptK c) (fun _ => η) (Hs i : Set _)},
    hHs, fun i => ⟨fun w hw => hw.1, fun w hw => hw.2⟩, ?_⟩
  intro y z hyk hyU hyz
  have hxR' := laurentPiece_mono G ch P V hRR' (g j) _ hyz
  set x := pairPt ch y z with hx
  set xm := modelPt G ch (g j) (algebraMap (RatFunc Fq) Ki rr) (algebraMap (RatFunc Fq) Ki cδ) x
    with hxm
  have hz' : (fun i => algebraMap (RatFunc Fq) Ki rr * xm (Sum.inr (Fin.castSucc i))) = z := by
    funext i
    simp only [hxm, modelPt, Sum.elim_inr, Fin.snoc_castSucc, hx, pairPt]
    exact mul_inv_cancel_left₀ hrrK _
  have hmz : xm ∈ modelZero Fs := by
    refine (hiff xm).mpr ⟨?_, ?_⟩
    · rw [hz']
      exact hxR'
    · rw [hz']
      simp only [hxm, modelPt, Sum.elim_inr, Fin.snoc_last, hx, pairPt]
  obtain ⟨i, hiS, s', hsm, hgerm⟩ := hstrat xm hmz hyU hyk
  -- (d): transfer the germ data from the model to the Laurent piece of radius `R'`, then `R`
  set S := anSetAt (ch.ptK c) (fun _ => η) (Hs i : Set (MvPowerSeries ch.PIdx Ki)) with hS
  obtain ⟨α, hαs, hαc, hαeq⟩ := model_germ_transfer G V P ch (g j) rr cδ hrr0 hcδ (modelZero Fs)
    hiff S x hxR'
  have h1 : GermFinOver S (laurentPiece ch P V R' (g j) ‖algebraMap (RatFunc Fq) Ki cδ‖ ∩
      {x' | (fun a => x' (Sum.inl a)) ∈ S}) x s' := by
    have hgerm' := hgerm
    unfold GermFinOver at hgerm' ⊢
    rw [hαeq] at hgerm'
    exact germ_transfer_alg α hαs _ _ hαc _ _ s' hgerm'
  have h2 : germIdeal x {w | w ∈ laurentPiece ch P V R (g j) ‖algebraMap (RatFunc Fq) Ki cδ‖ ∧
      (fun a => w (Sum.inl a)) ∈ S} =
      germIdeal x (laurentPiece ch P V R' (g j) ‖algebraMap (RatFunc Fq) Ki cδ‖ ∩
        {x' | (fun a => x' (Sum.inl a)) ∈ S}) := by
    have hset : {w | w ∈ laurentPiece ch P V R (g j) ‖algebraMap (RatFunc Fq) Ki cδ‖ ∧
        (fun a => w (Sum.inl a)) ∈ S} =
        (laurentPiece ch P V R' (g j) ‖algebraMap (RatFunc Fq) Ki cδ‖ ∩
          {x' | (fun a => x' (Sum.inl a)) ∈ S}) ∩ {w | ∀ i, ‖w (Sum.inr i)‖ ≤ R} := by
      ext w
      constructor
      · rintro ⟨hw, hwS⟩
        exact ⟨⟨laurentPiece_mono G ch P V hRR' (g j) _ hw, hwS⟩, hw.1.1.1⟩
      · rintro ⟨⟨⟨⟨⟨-, he⟩, hrow⟩, hg⟩, hwS⟩, hn⟩
        exact ⟨⟨⟨⟨hn, he⟩, hrow⟩, hg⟩, hwS⟩
    rw [hset]
    refine germIdeal_inter_eq x _ _ hR fun w hw k => ?_
    have := IsUltrametricDist.norm_add_le_max (w (Sum.inr k) - x (Sum.inr k)) (x (Sum.inr k))
    rw [sub_add_cancel] at this
    exact this.trans (max_le (hw _) (hyz.1.1.1 k))
  refine ⟨i, ⟨hyz, hiS⟩, s', hsm, ?_⟩
  rw [h2]
  exact h1

/-! ## The assembly -/

/-- **`strata`** (`Proofs/Sec7CountIncid.lean`), from `incid_u_bound` and `strata_local`. -/
theorem strata_fin (V : Set (Fin G.n → Kb)) {l : ℕ}
    (g : Fin l → MvPolynomial (Fin G.n) Kb) (P : PeriodData G Ki)
    (R : ℝ) (hR : 0 < R) (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (hδ₀k : ∃ c : RatFunc Fq, c ≠ 0 ∧ ‖algebraMap (RatFunc Fq) Ki c‖ = δ₀) (cM : ℝ)
    (ch : Chart G)
    (hfin : ∀ (R : ℝ) (y : ch.PIdx → Ki), (incidFibre ch P V R y).Finite) (j : Fin l) :
    ∃ (J : ℕ) (cy : Fin J → ch.PIdx → RatFunc Fq) (η : Fin J → ℝ)
      (Hs : Fin J → Finset (MvPowerSeries ch.PIdx Ki))
      (X : Fin J → Set (ch.PIdx ⊕ Fin G.n → Ki)),
      (∀ i, (∃ e : RatFunc Fq, e ≠ 0 ∧ ‖algebraMap (RatFunc Fq) Ki e‖ = η i) ∧
        (∀ h ∈ Hs i, MvPowerSeries.IsRestricted (fun _ => η i) h) ∧
        IsOverFiniteKinf Fq Ki (coeffSet (Hs i : Set (MvPowerSeries ch.PIdx Ki)))) ∧
      (∀ i, X i ⊆ laurentPiece ch P V R (g j) δ₀ ∧
        ∀ w ∈ X i, (fun a => w (Sum.inl a)) ∈
          anSetAt (ch.ptK (cy i)) (fun _ => η i) (Hs i : Set (MvPowerSeries ch.PIdx Ki))) ∧
      ∀ M₀ : ch.MIdx → RatFunc Fq, (∀ b, ‖algebraMap (RatFunc Fq) Ki (M₀ b)‖ ≤ cM) →
        ∀ (u : ch.UIdx → RatFunc Fq) (z : Fin G.n → Ki),
          pairPt ch (ch.ptK (Sum.elim M₀ u)) z ∈ laurentPiece ch P V R (g j) δ₀ →
          ∃ i, pairPt ch (ch.ptK (Sum.elim M₀ u)) z ∈ X i ∧ ∃ s' : ℕ,
            IsSmoothAt (anSetAt (ch.ptK (cy i)) (fun _ => η i)
              (Hs i : Set (MvPowerSeries ch.PIdx Ki))) (ch.ptK (Sum.elim M₀ u)) s' ∧
            germIdeal (pairPt ch (ch.ptK (Sum.elim M₀ u)) z) (X i) ≠ ⊤ ∧
            ∀ 𝔮 ∈ (germIdeal (pairPt ch (ch.ptK (Sum.elim M₀ u)) z) (X i)).minimalPrimes,
              germDim 𝔮 = s' ∧
              ∃ h : germIdeal (ch.ptK (Sum.elim M₀ u)) (anSetAt (ch.ptK (cy i)) (fun _ => η i)
                  (Hs i : Set (MvPowerSeries ch.PIdx Ki))) ≤
                  𝔮.comap (renameConv (K := Ki)
                    (Function.Embedding.inl (α := ch.PIdx) (β := Fin G.n))),
                (Ideal.quotientMap 𝔮 (renameConv (K := Ki)
                  (Function.Embedding.inl (α := ch.PIdx) (β := Fin G.n))) h).Finite := by
  classical
  obtain ⟨C, hC⟩ := incid_u_bound G V P ch R cM
  set ρ : ℝ := max cM C with hρ
  set D : Set (ch.PIdx → Ki) := {y | (∀ a, ‖y a‖ ≤ ρ) ∧ ∀ a, y a ∈ kinf Fq Ki} with hD
  have hloc := fun (y : {y : ch.PIdx → Ki // ∀ a, y a ∈ kinf Fq Ki}) =>
    strata_local_fin G V g P R hR δ₀ hδ₀ hδ₀k ch hfin j y.1 y.2
  choose cf ηf hηf hmemf Jf Hsf Xf h1f h2f h3f using hloc
  have hηpos : ∀ y, 0 < ηf y := fun y => by
    obtain ⟨e, he, hne⟩ := hηf y
    rw [← hne]
    exact norm_pos_iff.mpr ((map_ne_zero _).mpr he)
  obtain ⟨t, ht⟩ := (isCompact_kinf_cube Fq Ki (σ := ch.PIdx) ρ).elim_finite_subcover
    (fun y => polydisc (ch.ptK (cf y)) (fun _ => ηf y))
    (fun y => isOpen_polydisc' _ (hηpos y))
    (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy.2⟩, hmemf ⟨y, hy.2⟩⟩)
  let Idx := Σ y : t, Fin (Jf y.1)
  let e : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
  refine ⟨Fintype.card Idx, fun i => cf (e.symm i).1.1, fun i => ηf (e.symm i).1.1,
    fun i => Hsf (e.symm i).1.1 (e.symm i).2, fun i => Xf (e.symm i).1.1 (e.symm i).2,
    fun i => ⟨hηf _, h1f _ _⟩, fun i => h2f _ _, ?_⟩
  intro M₀ hM₀ u z hmem
  have hyk : ∀ a, ch.ptK (Sum.elim M₀ u) a ∈ kinf Fq Ki := fun a => Sec7Proofs.algebraMap_mem_kinf _
  have hyD : ch.ptK (Sum.elim M₀ u) ∈ D := by
    refine ⟨fun a => ?_, hyk⟩
    rcases a with b | a
    · exact (hM₀ b).trans (le_max_left _ _)
    · exact (hC M₀ u z hM₀ hmem.1 a).trans (le_max_right _ _)
  obtain ⟨y, hyt, hyU⟩ := Set.mem_iUnion₂.mp (ht hyD)
  obtain ⟨i', hX, s', hsm, hne, hmin⟩ := h3f y _ z hyk hyU hmem
  obtain ⟨k, hk⟩ : ∃ k, e.symm k = ⟨⟨y, hyt⟩, i'⟩ := ⟨_, e.symm_apply_apply _⟩
  refine ⟨k, ?_⟩
  beta_reduce
  rw [hk]
  exact ⟨hX, s', hsm, hne, hmin⟩


/-- Adapted from `ZilberPinkLowDim.Sec7Proofs.count_incid_chart` (`Proofs/Sec7CountIncid.lean`). -/
theorem count_incid_chart_fin (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (hBK : H_BinyaminiKato Fq Ki)
    (hG : IsNormalized G) (hmax : HasMaxOrders G) (K : IntermediateField (RatFunc Fq) Kb)
    (hK : IsGoodField G K) (V : Set (Fin G.n → Kb)) (hV : IsIrred V) (hVK : IsDefinedOver K V)
    {l : ℕ}
    (g : Fin l → MvPolynomial (Fin G.n) Kb) (P : PeriodData G Ki)
    (R : ℝ) (hR : 0 < R) (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (hδ₀k : ∃ c : RatFunc Fq, c ≠ 0 ∧ ‖algebraMap (RatFunc Fq) Ki c‖ = δ₀) (cM : ℝ)
    (ch : Chart G)
    (hfin : ∀ (R : ℝ) (y : ch.PIdx → Ki), (incidFibre ch P V R y).Finite) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M₀ : ch.MIdx → RatFunc Fq,
      (∀ b, ‖algebraMap (RatFunc Fq) Ki (M₀ b)‖ ≤ cM) →
      ∀ Ht : ℝ, 1 ≤ Ht → (countedIncid G K V P ch R g δ₀ M₀ Ht).Finite ∧
        ((countedIncid G K V P ch R g δ₀ M₀ Ht).ncard : ℝ) ≤ C * Ht ^ ε := by
  classical
  have : IsAlgClosed Ki := CinfField.algClosed (Fq := Fq)
  obtain ⟨c₁, hc₁⟩ := fibre_card_fin G V g P R hR δ₀ hδ₀ cM ch hfin
  choose J cy η Hs X hball hX hcov using fun j : Fin l =>
    strata_fin G V g P R hR δ₀ hδ₀ hδ₀k cM ch hfin j
  choose Cb c₀ Nl hCb hbk using fun (j : Fin l) (i : Fin (J j)) =>
    Sec7BKBall.bk_ball_proof G hBK ch (cy j i) (η j i) (hball j i).1 (Hs j i) (hball j i).2.1 (hball j i).2.2 ε hε
  set B : ∀ j, Fin (J j) → ℕ := fun j i => max (c₀ j i) (Nl j i) with hB
  refine ⟨∑ j, ∑ i, Cb j i * ((c₁ : ℝ) * (B j i : ℝ)), ?_, ?_⟩
  · exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
      mul_nonneg (hCb j i) (by positivity)
  intro M₀ hM₀ Ht hHt
  choose pcs hpcard hpcov hpkind using fun (j : Fin l) (i : Fin (J j)) => hbk j i M₀ Ht hHt
  set S : ∀ j, Fin (J j) → Set (ch.PIdx → Ki) := fun j i =>
    anSetAt (ch.ptK (cy j i)) (fun _ => η j i) (Hs j i : Set (MvPowerSeries ch.PIdx Ki)) with hS
  set CI := countedIncid G K V P ch R g δ₀ M₀ Ht with hCI
  let T : ∀ j, Fin (J j) → Set (ch.UIdx → Ki) → Set ((ch.UIdx → RatFunc Fq) × (Fin G.n → Ki)) :=
    fun j i Pc => {w | w ∈ CI ∧ pairPt ch (ch.ptK (Sum.elim M₀ w.1)) w.2 ∈ X j i ∧
      HasBranches (S j i) (X j i) (pairPt ch (ch.ptK (Sum.elim M₀ w.1)) w.2) ∧
      (fun a => algebraMap (RatFunc Fq) Ki (w.1 a)) ∈ Pc}
  -- every counted point lies in some `T j i Pc`
  have hsub : CI ⊆ ⋃ j ∈ (Finset.univ : Finset (Fin l)),
      ⋃ i ∈ (Finset.univ : Finset (Fin (J j))), ⋃ Pc ∈ pcs j i, T j i Pc := by
    rintro ⟨u, z⟩ hw
    obtain ⟨hht, hzR, hrow, ⟨j, hj⟩, x, hxo, x', hx', hz, -⟩ := id hw
    have hx'V : x' ∈ V := (conj_optimal G hG K hK V hVK x hxo x' hx').2.1 rfl
    have hpair : pairPt ch (ch.ptK (Sum.elim M₀ u)) z ∈ laurentPiece ch P V R (g j) δ₀ := by
      refine ⟨⟨⟨hzR, ?_⟩, hrow⟩, hj⟩
      change G.expPt Ki z ∈ baseExt V
      rw [hz]
      exact embPt_mem_baseExt V x' hx'V
    obtain ⟨i, hXi, s', hsm, hne, hmin⟩ := hcov j M₀ hM₀ u z hpair
    have hbr : HasBranches (S j i) (X j i) (pairPt ch (ch.ptK (Sum.elim M₀ u)) z) :=
      dominance_proof (Fq := Fq) (S j i) (X j i) _ s' hsm hne hmin
    have hyS : Sum.elim (fun a => algebraMap (RatFunc Fq) Ki (M₀ a))
        (fun a => algebraMap (RatFunc Fq) Ki (u a)) ∈ S j i := by
      rw [← ptK_elim]
      exact (hX j i).2 _ hXi
    obtain ⟨Pc, hPc, hu⟩ := hpcov j i ⟨⟨u, rfl, hht⟩, hyS⟩
    simp only [Set.mem_iUnion]
    exact ⟨j, Finset.mem_univ _, i, Finset.mem_univ _, Pc, hPc, hw, hXi, hbr, hu⟩
  -- each `T j i Pc` is finite with at most `c₁ max(c₀, N_l)` points
  have hTb : ∀ j i, ∀ Pc ∈ pcs j i, (T j i Pc).Finite ∧
      ((T j i Pc).ncard : ℝ) ≤ (c₁ : ℝ) * (B j i : ℝ) := by
    intro j i Pc hPc
    set Uset := Prod.fst '' T j i Pc with hUset
    have hU : Uset.Finite ∧ Uset.ncard ≤ B j i := by
      rcases hpkind j i Pc hPc with ⟨hPfin, hPcard⟩ | ⟨b, Zs, hb, hZs, hpts⟩
      · have hinj : Set.InjOn (fun u : ch.UIdx → RatFunc Fq =>
            fun a => algebraMap (RatFunc Fq) Ki (u a)) Uset := fun u _ u' _ h =>
          funext fun a => (algebraMap (RatFunc Fq) Ki).injective (congrFun h a)
        have hmaps : Set.MapsTo (fun u : ch.UIdx → RatFunc Fq =>
            fun a => algebraMap (RatFunc Fq) Ki (u a)) Uset Pc := by
          rintro _ ⟨w, hw, rfl⟩
          exact hw.2.2.2
        refine ⟨Set.Finite.of_finite_image (hPfin.subset (Set.image_subset_iff.2 hmaps)) hinj, ?_⟩
        exact (Set.ncard_le_ncard_of_injOn _ hmaps hinj hPfin).trans
          (hPcard.trans (le_max_left _ _))
      · have hL := leaf_card_fin G hP hT hG hmax K hK V hV hVK P ch R M₀ (S j i) (X j i)
          (fun w hw => ((hX j i).1 hw).1) (hX j i).2 b hb Zs hZs Uset (by
            rintro _ ⟨⟨u, z⟩, ⟨hw, hXi, hbr, hu⟩, rfl⟩
            obtain ⟨a', c, ρ, 𝔔, hρ, h𝔔, hdim, hmem, hsubS, hzar⟩ := hpts _ hu
            obtain ⟨-, -, -, -, x, hxo, x', hx', hz, k, N, a, t', -, hN, ha, hat, hxt, hker⟩ := hw
            obtain ⟨t, Rel, hcl, hlie⟩ :=
              counted_closure G (Ki := Ki) hP hT hG hmax x' k N a t' hN ha hat hxt
            exact ⟨a', x', t, Rel, z, conj_optimal G hG K hK V hVK x hxo x' hx', hcl,
              fun z' => (hlie z').trans (hker z'), hz, hXi, hbr, c, ρ, 𝔔, hρ, h𝔔, hdim, hmem,
              hsubS, hzar⟩)
        exact ⟨hL.1, hL.2.trans (le_max_right _ _)⟩
    have hF := ncard_le_of_subset_sigma (T j i Pc) Uset
      (fun u => {z : Fin G.n → Ki | pairPt ch (ch.ptK (Sum.elim M₀ u)) z ∈
        laurentPiece ch P V R (g j) δ₀}) c₁
      (fun w hw => ⟨⟨w, hw, rfl⟩, (hX j i).1 hw.2.1⟩) hU.1 (fun u _ => hc₁ M₀ hM₀ u j)
    refine ⟨hF.1, ?_⟩
    have : (T j i Pc).ncard ≤ c₁ * B j i :=
      hF.2.trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ hU.2)
    exact_mod_cast this
  -- sum up
  have hji : ∀ j i, (⋃ Pc ∈ pcs j i, T j i Pc).Finite ∧
      ((⋃ Pc ∈ pcs j i, T j i Pc).ncard : ℝ) ≤ Cb j i * ((c₁ : ℝ) * (B j i : ℝ)) * Ht ^ ε := by
    intro j i
    obtain ⟨h1, h2⟩ := ncard_biUnion_le_sum (pcs j i) (T j i) (fun _ => (c₁ : ℝ) * (B j i : ℝ))
      (hTb j i)
    refine ⟨h1, h2.trans ?_⟩
    rw [Finset.sum_const, nsmul_eq_mul]
    calc ((pcs j i).card : ℝ) * ((c₁ : ℝ) * (B j i : ℝ)) ≤
        (Cb j i * Ht ^ ε) * ((c₁ : ℝ) * (B j i : ℝ)) :=
          mul_le_mul_of_nonneg_right (hpcard j i) (by positivity)
      _ = Cb j i * ((c₁ : ℝ) * (B j i : ℝ)) * Ht ^ ε := by ring
  have hj : ∀ j, (⋃ i ∈ (Finset.univ : Finset (Fin (J j))), ⋃ Pc ∈ pcs j i, T j i Pc).Finite ∧
      ((⋃ i ∈ (Finset.univ : Finset (Fin (J j))), ⋃ Pc ∈ pcs j i, T j i Pc).ncard : ℝ) ≤
        ∑ i, Cb j i * ((c₁ : ℝ) * (B j i : ℝ)) * Ht ^ ε := fun j =>
    ncard_biUnion_le_sum _ _ _ fun i _ => hji j i
  obtain ⟨hfin, hcard⟩ := ncard_biUnion_le_sum _ _ _ fun j (_ : j ∈ Finset.univ) => hj j
  refine ⟨hfin.subset hsub, ?_⟩
  calc (CI.ncard : ℝ) ≤ _ := by exact_mod_cast Set.ncard_le_ncard hsub hfin
    _ ≤ _ := hcard
    _ = (∑ j, ∑ i, Cb j i * ((c₁ : ℝ) * (B j i : ℝ))) * Ht ^ ε := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm

/-- **The count of [LD, Theorem 7.11] for a family of charts with finite incidence fibres**
(adapted from `ZilberPinkLowDim.Sec7Proofs.count_incid_proof`): uniform in the chart because there
are finitely many charts. -/
theorem count_incid_of_fin (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq)
    (hBK : H_BinyaminiKato Fq Ki) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K) (V : Set (Fin G.n → Kb))
    (hV : IsIrred V) (hVK : IsDefinedOver K V) (P : PeriodData G Ki) (good : Chart G → Prop)
    (hfin : ∀ ch : Chart G, good ch → ∀ (R : ℝ) (y : ch.PIdx → Ki),
      (incidFibre ch P V R y).Finite) {l : ℕ}
    (g : Fin l → MvPolynomial (Fin G.n) Kb) (hgK : ∀ j e, (g j).coeff e ∈ K)
    (R : ℝ) (hR : 0 < R) (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (hδ₀k : ∃ c : RatFunc Fq, c ≠ 0 ∧ ‖algebraMap (RatFunc Fq) Ki c‖ = δ₀) (cM : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ (ch : Chart G), good ch →
      ∀ M₀ : ch.MIdx → RatFunc Fq, (∀ b, ‖algebraMap (RatFunc Fq) Ki (M₀ b)‖ ≤ cM) →
      ∀ Ht : ℝ, 1 ≤ Ht → (countedIncid G K V P ch R g δ₀ M₀ Ht).Finite ∧
        ((countedIncid G K V P ch R g δ₀ M₀ Ht).ncard : ℝ) ≤ C * Ht ^ ε := by
  classical
  intro ε hε
  have : Finite (Chart G) := finite_chart G
  have : Fintype (Chart G) := Fintype.ofFinite _
  have hex : ∀ ch : Chart G, ∃ C : ℝ, 0 ≤ C ∧ (good ch → ∀ M₀ : ch.MIdx → RatFunc Fq,
      (∀ b, ‖algebraMap (RatFunc Fq) Ki (M₀ b)‖ ≤ cM) →
      ∀ Ht : ℝ, 1 ≤ Ht → (countedIncid G K V P ch R g δ₀ M₀ Ht).Finite ∧
        ((countedIncid G K V P ch R g δ₀ M₀ Ht).ncard : ℝ) ≤ C * Ht ^ ε) := by
    intro ch
    by_cases hch : good ch
    · obtain ⟨C, hC, h⟩ := count_incid_chart_fin G hP hT hBK hG hmax K hK V hV hVK g P R hR
        δ₀ hδ₀ hδ₀k cM ch (hfin ch hch) ε hε
      exact ⟨C, hC, fun _ => h⟩
    · exact ⟨0, le_rfl, fun h => absurd h hch⟩
  choose Cf hCf hcount using hex
  refine ⟨∑ ch, Cf ch, Finset.sum_nonneg fun ch _ => hCf ch, fun ch hch M₀ hM₀ Ht hHt => ?_⟩
  obtain ⟨h1, h2⟩ := hcount ch hch M₀ hM₀ Ht hHt
  refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  exact Finset.single_le_sum (fun ch _ => hCf ch) (Finset.mem_univ ch)

end Strata

end

end ZilberPinkCurves.BHCount
