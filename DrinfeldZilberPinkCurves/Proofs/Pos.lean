module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkCurves.Infra.Stmts
public import DrinfeldZilberPinkLowDim.Proofs.Sec5Approx
public import DrinfeldZilberPinkLowDim.Proofs.Sec5Continuity
public import DrinfeldZilberPinkLowDim.Proofs.Sec5ContinuityGen
public import DrinfeldZilberPinkLowDim.Infra.ConvSubst
public import DrinfeldZilberPinkCurves.Infra.FibreDegree
public import DrinfeldZilberPinkCurves.Infra.IsolatedCoords
public import DrinfeldZilberPinkCurves.Proofs.OpenMap
public import DrinfeldZilberPinkCurves.Proofs.PosCount
public import DrinfeldZilberPinkCurves.Proofs.PosOpenmap

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# `prop:pos` (leaf P-POS, `weierstrass-opus`)

Manuscript: Proposition 4.2 of the release manuscript (`main.tex`, lines 207-232). Discharged by
`pos_of_deps (hom : OpenmapStmt) : PosStmt Fq Kb`.

## Statement-first split

The proof follows the manuscript in four steps. Each step is a separate lemma.

* `exists_isolated_coords` (step 1, rigid dimension theory): among `s` restricted power series on
  the closed unit polydisc `𝔹^d` all of whose joint fibres are finite, some `d` have a point
  `z_0` isolated in its fibre. Paper: first paragraph of the proof (Krull's principal ideal
  theorem in the local rings of the affinoid, Conrad, Lemma 2.1.5 and Theorem 1.1.3).
* `approx_rows` (step 2, proved): rows `m_N` over `B_λ` with `|T^N b - m_N| ≤ ρ` ([LD, Lemma 5.3],
  `Sec5.approx_proof`), stated as `|b - T^{-N} m_N| ≤ ρ q^{-N}`.
* `openmap_step` (step 2, the use of `lem:openmap`): `ε B^d ⊆ F_N(B^d)` for large `N`, where
  `F_N(z) = θ^{-N} ι(m_N)(ℓ(x(z)) - ℓ(x_0))` on a polydisc around `z_0` rescaled to `𝔹^d`.
* `count_step` (step 3, the period count): for `ξ` in a ball of `C_∞^d`, the fibre of
  `f_{m_N}|_{X(C_∞)}` over `ξ` has at least `c q^{N ∑ r}` points.
* `le_genDeg_of_ball_fibres` (step 4, algebraic geometry): if every fibre over a ball of positive
  radius has at least `M` points, then the degree `[k̄(X) : k̄(f)]` is at least `M` (a ball is
  Zariski dense, and generic fibres have `[k̄(X) : k̄(f)]_sep` points).
* Assembly (`pos_of_deps`, proved): `δ_X(T^{-N} m_N) = q^{-N ∑ r} Δ_X(m_N) ≥ c`
  (`Sec5.deltaE_smul_T_gen`) and continuity of `δ_X` (`Sec5.continuity_proof`).
-/

universe u v w z

namespace ZilberPinkCurves.Pos

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5 Filter
open scoped Topology

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb)

/-- `h_k(z) = ι(b_k)(L(z))` for rows `b_k` over `E_{λ,∞}`. -/
def hRow {Ki : Type*} [NormedField Ki] [Algebra Kb Ki] {d : ℕ} {ι : Type*}
    (blk : ι → Fin G.cd.ℓ) (b : ∀ k, G.Idx (blk k) → Einf G (blk k))
    (L : Fin G.n → MvPowerSeries (Fin d) Ki) (k : ι) (z : Fin d → Ki) : Ki :=
  ∑ j, iotaE G Ki (blk k) (b k j) * evalPS (L j.1) z

/-- `ι(m_k)(L(z))` for rows `m_k` with entries in `k̄` (differentials of endomorphisms). -/
def hRowK {Ki : Type*} [NormedField Ki] [Algebra Kb Ki] {d : ℕ} {ι : Type*}
    (blk : ι → Fin G.cd.ℓ) (m : ∀ k, G.Idx (blk k) → Kb)
    (L : Fin G.n → MvPowerSeries (Fin d) Ki) (k : ι) (z : Fin d → Ki) : Ki :=
  ∑ j, algebraMap Kb Ki (m k j) * evalPS (L j.1) z

/-! ## Step 1: `d` coordinates with an isolated point -/

/-- **Step 1** (proved in `Infra/IsolatedCoords.lean`). Let `H_1, …, H_s` be functions on the closed unit polydisc `𝔹^d` of a
complete algebraically closed nontrivially normed ultrametric field, each given by a restricted
power series, such that every joint fibre `{z ∈ 𝔹^d | H(z) = c}` is finite. Then some `d` of them
have a point `z_0 ∈ 𝔹^d` isolated in its fibre.

Route (manuscript, proof of `prop:pos`, first paragraph): impose the equations one at a time.
If after `k < d` equations `H_{i_1} = c_1, …, H_{i_k} = c_k` a component `Z_k` of positive
dimension passes through a point off the other components, some unused `H_i` is nonconstant on
`Z_k` (otherwise `Z_k` lies in a joint fibre, which is finite); imposing `H_i = H_i(x')` at a point
`x' ∈ Z_k` off the other components lowers the local dimension at `x'` by Krull's principal ideal
theorem in the noetherian local ring of the affinoid at `x'`. After at most `d` steps the local
dimension is `0`; pad with unused coordinates. Locators: Bosch-Güntzer-Remmert, Section 7.1.1
(Tate algebras noetherian, Jacobson), Conrad, Ann. Inst. Fourier 49 (1999), Lemma 2.1.5 and
Theorem 1.1.3 (catenarity, equidimensionality). Only the inequality "dimension drops" is used.

Suggested Lean route (global, no catenarity): in `T = Ki⟨z⟩` (noetherian, Jacobson, points =
maximal ideals, all of height `d`: Tau Ceti `TateAlgebra/KrullDimension`, `Nullstellensatz`),
keep a minimal prime `P_k` over `J_k = (H_i - c_i : i ∈ I_k)` with `dim T/P_k ≤ d - k`. Some `H_i`
is nonconstant on `V(P_k)` (else `V(P_k)` is finite, so `P_k` is maximal by Jacobson); pick `p` in
`V(P_k)` off the other minimal primes of `J_k` (Jacobson again), add `H_i - H_i(p)` and let
`P_{k+1} ⊆ 𝔪_p` be minimal over `J_{k+1}`; then `P_{k+1} ⊋ P_k`. When `P_k = 𝔪_p`, Krull's height
theorem gives `k ≥ d`, so `k = d`; minimality of `𝔪_p` over `J` gives `u 𝔪_p^n ⊆ J` with
`u(p) ≠ 0`, hence isolation near `p` (continuity of `u`). -/
theorem exists_isolated_coords {Ki : Type*} [NontriviallyNormedField Ki] [IsUltrametricDist Ki]
    [CompleteSpace Ki] [IsAlgClosed Ki] {d s : ℕ} (hd : 1 ≤ d)
    (H : Fin s → (Fin d → Ki) → Ki)
    (hH : ∀ k, ∃ P : MvPowerSeries (Fin d) Ki, MvPowerSeries.IsRestricted (fun _ => (1 : ℝ)) P ∧
      ∀ z ∈ unitBall Ki d, H k z = evalPS P z)
    (hfib : ∀ c : Fin s → Ki, {z | z ∈ unitBall Ki d ∧ ∀ k, H k z = c k}.Finite) :
    ∃ I : Finset (Fin s), I.card = d ∧ ∃ z₀ ∈ unitBall Ki d, ∃ ρ : ℝ, 0 < ρ ∧
      ∀ z ∈ unitBall Ki d, (∀ i, ‖z i - z₀ i‖ ≤ ρ) → (∀ k ∈ I, H k z = H k z₀) → z = z₀ :=
  IsolatedCoords.exists_isolated_coords_proof H hH hfib

/-! ## Step 2: approximating rows and the open mapping lemma -/

/-- **Step 2a** ([LD, Lemma 5.3], proved below): rows `m_N` over `B_λ` with
`|b - T^{-N} m_N| ≤ ρ q^{-N}`. -/
theorem approx_rows (hmax : HasMaxOrders G) {ι : Type*} [Fintype ι] (blk : ι → Fin G.cd.ℓ)
    (b : ∀ k, G.Idx (blk k) → Einf G (blk k)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ m : ℕ → ∀ k, G.Idx (blk k) → G.E (blk k),
      (∀ N k i, ((m N k i : G.E (blk k)) : Kb) ∈ endDiffs (G.cd.ψ (blk k))) ∧
      ∀ N k i, ‖b k i - coeE G (Sec5.tInvEB G (blk k) N * m N k i)‖ ≤
        ρ * (Fintype.card Fq : ℝ) ^ (-(N : ℤ)) := by
  classical
  choose ρf hρf hap using fun lam => Sec5.approx_proof G lam
  have hex : ∀ (N : ℕ) (k : ι) (i : G.Idx (blk k)), ∃ c ∈ intE G (blk k),
      ‖coeE G (algebraMap (RatFunc Fq) (G.E (blk k)) (RatFunc.X ^ N)) * b k i - coeE G c‖ ≤
        ρf (blk k) := fun N k i => hap _ _
  choose m hmI hmle using hex
  have hsum : ∀ lam, ρf lam ≤ 1 + ∑ l, ρf l := fun lam => by
    have := Finset.single_le_sum (f := ρf) (fun l _ => (hρf l).le) (Finset.mem_univ lam)
    linarith
  have hpos : 0 < 1 + ∑ l, ρf l := by
    have := Finset.sum_nonneg (s := Finset.univ) (fun l _ => (hρf l).le)
    linarith
  refine ⟨1 + ∑ l, ρf l, hpos, m, fun N k i => hmax (blk k) _ (m N k i).2 (hmI N k i), ?_⟩
  intro N k i
  set t : G.E (blk k) := algebraMap (RatFunc Fq) (G.E (blk k)) (RatFunc.X ^ N)
  have ht : Sec5.tInvEB G (blk k) N * t = 1 := by
    simp only [Sec5.tInvEB, t, ← map_mul]
    rw [inv_mul_cancel₀ (pow_ne_zero _ RatFunc.X_ne_zero), map_one]
  have hc : ∀ x y : G.E (blk k), coeE G (x * y) = coeE G x * coeE G y := fun x y =>
    map_mul (coeEHom G (blk k)) x y
  have h1 : coeE G (1 : G.E (blk k)) = 1 := map_one (coeEHom G (blk k))
  have heq : b k i - coeE G (Sec5.tInvEB G (blk k) N * m N k i) =
      coeE G (Sec5.tInvEB G (blk k) N) * (coeE G t * b k i - coeE G (m N k i)) := by
    rw [mul_sub, ← mul_assoc, ← hc, ht, h1, one_mul, hc]
  have hn : ‖coeE G (Sec5.tInvEB G (blk k) N)‖ = (Fintype.card Fq : ℝ) ^ (-(N : ℤ)) := by
    rw [Sec5.norm_coeE]
    exact Sec5.absEAbv_tInvEB G (blk k) N
  rw [heq, norm_mul, hn, mul_comm]
  have hq : (0 : ℝ) ≤ (Fintype.card Fq : ℝ) ^ (-(N : ℤ)) := by positivity
  exact mul_le_mul_of_nonneg_right ((hmle N k i).trans (hsum _)) hq

/-- **Step 2b** (proved in `Proofs/PosOpenmap.lean`; the application of `lem:openmap`). If `z_0` is isolated in its fibre of
`h = ι(b) ∘ L` and `T^{-N} m_N → b`, there is `ε ≠ 0` such that for all large `N` every
`θ^N ε t` with `t ∈ 𝔹^d` is a value of `z ↦ ι(m_N)(L(z) - L(z_0))` on `𝔹^d`.

Route (manuscript): choose `π ∈ Ki^×` small, put `F(w) = ι(b)(L(z_0 + π w) - L(z_0))` and
`F_N(w) = θ^{-N} ι(m_N)(L(z_0 + π w) - L(z_0))` (restricted series in `w`, recentering at `z_0`
and rescaling by `π`); `F^{-1}(0) = {0}` on `𝔹^d` by isolation, `F(0) = F_N(0) = 0`, and
`‖F_N - F‖ ≤ ρ q^{-N} ‖L‖` coefficientwise (`iotaE` is isometric on `E_λ`, unique place above
`∞`). `OpenmapStmt` gives `ε`. -/
theorem openmap_step (hom : OpenmapStmt.{z}) {Ki : Type z} [NormedField Ki] [IsUltrametricDist Ki]
    [Algebra (RatFunc Fq) Ki] [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]
    (hG : IsNormalized G) (X : Set (Fin G.n → Kb)) (d : ℕ)
    (L : Fin G.n → MvPowerSeries (Fin d) Ki) (hL : LogChart G Ki X d L)
    {ι : Type} [Fintype ι] (hι : Fintype.card ι = d) (blk : ι → Fin G.cd.ℓ)
    (b : ∀ k, G.Idx (blk k) → Einf G (blk k)) (z₀ : Fin d → Ki) (hz₀ : z₀ ∈ unitBall Ki d)
    (ρ₀ : ℝ) (hρ₀ : 0 < ρ₀)
    (hiso : ∀ z ∈ unitBall Ki d, (∀ i, ‖z i - z₀ i‖ ≤ ρ₀) →
      (∀ k, hRow G blk b L k z = hRow G blk b L k z₀) → z = z₀)
    (ρ : ℝ) (m : ℕ → ∀ k, G.Idx (blk k) → G.E (blk k))
    (hm : ∀ N k i, ‖b k i - coeE G (Sec5.tInvEB G (blk k) N * m N k i)‖ ≤
      ρ * (Fintype.card Fq : ℝ) ^ (-(N : ℤ))) :
    ∃ ε : Ki, ε ≠ 0 ∧ ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ t : ι → Ki, (∀ k, ‖t k‖ ≤ 1) →
      ∃ w ∈ unitBall Ki d, ∀ k,
        hRowK G blk (fun k i => (m N k i : Kb)) L k w -
          hRowK G blk (fun k i => (m N k i : Kb)) L k z₀ = theta Fq Ki ^ N * ε * t k :=
  PosOpenmap.openmap_step_proof G hom d L hL.1 hι blk b z₀ hz₀ ρ₀ hρ₀ hiso ρ m hm

/-! ## Step 3: the period count -/

/-- **Step 3** (proved in `Proofs/PosCount.lean`; the period count). Under the conclusion of `openmap_step`, for all large
`N` there is a ball of `C_∞^d` over each point `ξ` of which the fibre of `f_{m_N}` on `X(C_∞)` has
at least `c q^{N ∑_k r_{λ(k)}}` points.

Route (manuscript): `f_{m_N}(e_{G'}(u)) = e_ψ(ι(m_N) u)` (`m_N` rows of endomorphisms). Fix an
`A`-basis `ω_{λ,1..r_λ}` of `Λ_{ψ_λ}`; the periods `∑ a_l ω_{λ,l}` with `deg a_l ≤ N - C_λ` have
norm `≤ |ε| q^N`, and there are `≥ c q^{N r_λ}` of them. For `ξ` close to `ξ_0 = f_{m_N}(x_0)`
take small logarithms `v_k` of `ξ_k - ξ_{0,k}`; each tuple of periods `(ω_k)` gives
`t = θ^{-N} ε^{-1} (v + ω) ∈ 𝔹^d`, a point `w` with `ι(m_N)(L(w) - L(z_0)) = v + ω`, hence
`f_{m_N}(x(w)) = ξ`; distinct tuples give distinct `w`, hence distinct `x(w)` (`LogChart`
injectivity). -/
theorem count_step {Ki : Type*} [NormedField Ki] [IsUltrametricDist Ki]
    [Algebra (RatFunc Fq) Ki] [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]
    (hG : IsNormalized G) (X : Set (Fin G.n → Kb)) (d : ℕ)
    (L : Fin G.n → MvPowerSeries (Fin d) Ki) (hL : LogChart G Ki X d L)
    {ι : Type} [Fintype ι] (blk : ι → Fin G.cd.ℓ) (z₀ : Fin d → Ki) (hz₀ : z₀ ∈ unitBall Ki d)
    (m : ℕ → ∀ k, G.Idx (blk k) → Kb) (hmB : ∀ N k i, m N k i ∈ endDiffs (G.cd.ψ (blk k)))
    (ε : Ki) (hε : ε ≠ 0) (N₀ : ℕ)
    (hsurj : ∀ N, N₀ ≤ N → ∀ t : ι → Ki, (∀ k, ‖t k‖ ≤ 1) →
      ∃ w ∈ unitBall Ki d, ∀ k,
        hRowK G blk (m N) L k w - hRowK G blk (m N) L k z₀ = theta Fq Ki ^ N * ε * t k) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₁ : ℕ, ∀ N, N₁ ≤ N → ∃ ξ₀ : ι → Ki, ∃ r : ℝ, 0 < r ∧
      ∀ ξ : ι → Ki, (∀ k, ‖ξ k - ξ₀ k‖ ≤ r) →
        ∃ S : Finset (Fin G.n → Ki), (∀ x ∈ S, x ∈ ptsOver Ki X ∧
          ∀ k, MvPolynomial.eval₂ (algebraMap Kb Ki) x (rowPolyB G G.cd.cls (m N k)) = ξ k) ∧
          c * (Fintype.card Fq : ℝ) ^ (N * ∑ k, (G.cd.ψ (blk k)).r) ≤ S.card :=
  PosCount.count_step_proof G hG X d L hL blk z₀ m hmB ε hε N₀ hsurj

/-! ## Step 4: many points in the fibres over a ball bound the degree -/

/-- **Step 4** (proved in `Infra/FibreDegree.lean`; algebraic geometry). Let `X ⊆ k̄^N` be irreducible of dimension `#ι` and
`f : X → 𝔸^ι` polynomial. If over every point `ξ` of a ball of positive radius in `K^ι` (`K ⊇ k̄`
an algebraically closed nontrivially normed field) the fibre of `f` on `X(K)` contains at least
`M` points, then `M ≤ [k̄(X) : k̄(f)]` (`genDeg`, `0` when `f` is not dominant).

Route (manuscript, end of the proof of `prop:pos`): a ball of positive radius is Zariski dense in
`𝔸^ι_K` (a nonzero polynomial does not vanish on a product of infinite sets). If `f` is not
dominant, its image lies in a proper hypersurface, so some fibre over the ball is empty. If it is
dominant, `X_K` is irreducible (`k̄` algebraically closed) and over a dense open subset of `𝔸^ι_K`
the fibres have exactly `[K(X_K) : K(f)]_sep = [k̄(X) : k̄(f)]_sep ≤ genDeg X f` points
(Shafarevich, Basic Algebraic Geometry 1, Theorem 2.29 / Section II.6.3). -/
theorem le_genDeg_of_ball_fibres {N : ℕ} (X : Set (Fin N → Kb)) (hX : IsIrred X) {ι : Type}
    [Fintype ι] (hι : Fintype.card ι = vdim X) (f : ι → MvPolynomial (Fin N) Kb) {Ki : Type*}
    [NontriviallyNormedField Ki] [IsAlgClosed Ki] [Algebra Kb Ki]
    (M : ℝ) (ξ₀ : ι → Ki) (r : ℝ) (hr : 0 < r)
    (h : ∀ ξ : ι → Ki, (∀ k, ‖ξ k - ξ₀ k‖ ≤ r) →
      ∃ S : Finset (Fin N → Ki), (∀ x ∈ S, x ∈ ptsOver Ki X ∧
        ∀ k, MvPolynomial.eval₂ (algebraMap Kb Ki) x (f k) = ξ k) ∧ M ≤ S.card) :
    M ≤ genDeg X f :=
  FibreDegree.le_genDeg_of_ball_fibres_proof X hX hι f M ξ₀ r hr h

/-! ## Assembly -/

theorem evalPS_smul' {Ki : Type*} [NormedField Ki] {σ : Type*} (c : Ki) (f : MvPowerSeries σ Ki)
    (x : σ → Ki) : evalPS (c • f) x = c * evalPS f x := by
  unfold evalPS
  simp only [MvPowerSeries.coeff_smul, mul_assoc]
  exact tsum_mul_left

/-- A finite linear combination of restricted series is restricted, and evaluates termwise on
`𝔹^d`. -/
theorem sum_smul_restricted {Ki : Type*} [NormedField Ki] [IsUltrametricDist Ki] [CompleteSpace Ki]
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
        Rigid.evalPS_add_of_isRestricted hca hr z hz, evalPS_smul', he z hz]

theorem hRow_restricted {Ki : Type*} [NormedField Ki] [IsUltrametricDist Ki] [CompleteSpace Ki]
    [Algebra Kb Ki] {d : ℕ} {ι : Type*} (blk : ι → Fin G.cd.ℓ)
    (b : ∀ k, G.Idx (blk k) → Einf G (blk k)) (L : Fin G.n → MvPowerSeries (Fin d) Ki)
    (hL : ∀ i, MvPowerSeries.IsRestricted (fun _ => (1 : ℝ)) (L i)) (k : ι) :
    ∃ P : MvPowerSeries (Fin d) Ki, MvPowerSeries.IsRestricted (fun _ => (1 : ℝ)) P ∧
      ∀ z ∈ unitBall Ki d, hRow G blk b L k z = evalPS P z := by
  obtain ⟨h1, h2⟩ := sum_smul_restricted Finset.univ (fun j : G.Idx (blk k) => iotaE G Ki (blk k) (b k j))
    (fun j => L j.1) (fun j => hL j.1)
  exact ⟨_, h1, fun z hz => (h2 z hz).symm⟩

/-- **`prop:pos`** from `lem:openmap`. -/
theorem pos_of_deps (hom : OpenmapStmt.{z}) : PosStmt.{v, w, z} Fq Kb := by
  intro G Ki _ _ _ _ _ _ hG hmax X hX d hd hd1 s blk b L hL hfib
  classical
  have : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  have : IsAlgClosed Ki := CinfField.algClosed (Fq := Fq)
  let : NontriviallyNormedField Ki := NontriviallyNormedField.ofNormNeOne
    ⟨theta Fq Ki, fun h => by
      have h' := CinfField.norm_theta (Fq := Fq) (K := Ki)
      rw [h, norm_zero] at h'
      have : (0 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.card_pos
      linarith, fun h => by
      have h' := CinfField.norm_theta (Fq := Fq) (K := Ki)
      rw [h] at h'
      have : 1 < Fintype.card Fq := Fintype.one_lt_card
      have : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast this
      linarith⟩
  -- Step 1.
  obtain ⟨I, hIcard, z₀, hz₀, ρ₀, hρ₀, hiso⟩ := exists_isolated_coords hd1
    (hRow G blk b L) (hRow_restricted G blk b L hL.1) hfib
  set blkI : I → Fin G.cd.ℓ := fun k => blk k.1
  set bI : ∀ k : I, G.Idx (blkI k) → Einf G (blkI k) := fun k => b k.1
  have hιd : Fintype.card I = d := by rw [Fintype.card_coe, hIcard]
  have hιX : Fintype.card I = vdim X := by rw [hιd, hd]
  -- Step 2.
  obtain ⟨ρ, hρ, m, hmB, hm⟩ := approx_rows G hmax blkI bI
  obtain ⟨ε, hε, N₀, hsurj⟩ := openmap_step G hom hG X d L hL hιd blkI bI z₀ hz₀ ρ₀ hρ₀
    (fun z hz hzr hk => hiso z hz hzr fun k hk' => hk ⟨k, hk'⟩) ρ m hm
  -- Step 3.
  obtain ⟨c, hc, N₁, hcount⟩ := count_step G hG X d L hL blkI z₀ hz₀
    (fun N k i => (m N k i : Kb)) hmB ε hε N₀ hsurj
  -- Step 4 and normalization: `δ_X(T^{-N} m_N) ≥ c` for `N ≥ N₁`.
  set R : ℕ := ∑ k, (G.cd.ψ (blkI k)).r
  have hq : (0 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.card_pos
  have hdel : ∀ N, N₁ ≤ N →
      c ≤ deltaE G G.cd.cls X blkI (fun k i => Sec5.tInvEB G (blkI k) N * m N k i) := by
    intro N hN
    obtain ⟨ξ₀, r, hr, hS⟩ := hcount N hN
    have hdeg := le_genDeg_of_ball_fibres X hX hιX
      (fun k => rowPolyB G G.cd.cls (fun i => (m N k i : Kb))) (Ki := Ki) _ ξ₀ r hr hS
    have hcl : IsClearing G G.cd.cls blkI (m N) (fun _ => 1) := fun k =>
      ⟨one_ne_zero, fun i => by simpa using hmB N k i⟩
    have hE : deltaE G G.cd.cls X blkI (m N) =
        (genDeg X (fun k => rowPolyB G G.cd.cls (fun i => (m N k i : Kb))) : ℝ) := by
      rw [Sec5.deltaE_eq_of_clearing G G.cd.cls X hX hιX blkI (m N) _ hcl]
      simp [absApow, normDeg]
    rw [Sec5.deltaE_smul_T_gen G hmax G.cd.cls X hX hιX blkI N (m N), hE]
    have hpow : (Fintype.card Fq : ℝ) ^ (-(N * R : ℕ) : ℤ) * (Fintype.card Fq : ℝ) ^ (N * R) = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hq.ne')]
    have hpos : (0 : ℝ) ≤ (Fintype.card Fq : ℝ) ^ (-(N * R : ℕ) : ℤ) := by positivity
    calc c = (Fintype.card Fq : ℝ) ^ (-(N * R : ℕ) : ℤ) * (c * (Fintype.card Fq : ℝ) ^ (N * R)) := by
          rw [mul_left_comm, hpow, mul_one]
      _ ≤ _ := by
          have he : (-(N * ∑ k, (G.cd.ψ (blkI k)).r : ℤ)) = (-(N * R : ℕ) : ℤ) := by
            simp [R]
          rw [he]
          exact mul_le_mul_of_nonneg_left hdeg hpos
  -- Continuity.
  obtain ⟨-, hcont, hcoe, -⟩ := Sec5.continuity_proof G hG hmax X hX (hd ▸ hd1) hιX blkI
  have htend : Tendsto (fun N => coeRows G G.cd.cls blkI
      (fun k i => Sec5.tInvEB G (blkI k) N * m N k i)) atTop (𝓝 bI) := by
    rw [tendsto_pi_nhds]
    intro k
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun N : ℕ => ρ * (Fintype.card Fq : ℝ) ^ (-(N : ℤ))) atTop (𝓝 0) := by
      have : Tendsto (fun N : ℕ => ((Fintype.card Fq : ℝ)⁻¹) ^ N) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (inv_lt_one_of_one_lt₀ (by exact_mod_cast Fintype.one_lt_card))
      simpa [zpow_neg, inv_pow] using this.const_mul ρ
    refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) h0
    rw [norm_sub_rev]
    exact hm N k i
  have hlim := (hcont.tendsto bI).comp htend
  have hge : c ≤ deltaExt G G.cd.cls X blkI bI :=
    ge_of_tendsto hlim (eventually_atTop.2 ⟨N₁, fun N hN => by
      simp only [Function.comp, hcoe]
      exact hdel N hN⟩)
  exact ⟨I, hIcard, lt_of_lt_of_le hc hge⟩


/-- **`prop:pos`**, with `lem:openmap` (`OpenMap.openmap_proof`). -/
theorem pos_proof : PosStmt.{v, w, z} Fq Kb := pos_of_deps OpenMap.openmap_proof

end

end ZilberPinkCurves.Pos
