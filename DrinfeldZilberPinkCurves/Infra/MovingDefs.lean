module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkLowDim.Proofs.Sec9DetKernel

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Definitions for `prop:moving` (leaf F-MOVING)

Manuscript: *The Zilber-Pink Conjecture for Curves in Products of Drinfeld Modules*, release v0.1.0,
`prop:moving` (l. 453-460) and its proof, which reruns the proof of [LD, Proposition 9.10] with
[LD, Lemmas 9.6-9.9] and two changes. Sorry-free definitions used by the proof files
`Proofs/Moving*.lean`.

* `seqIn U A`: the elements of `𝒦` represented by a sequence with `a_n ∈ A_n` for `𝒰`-most `n`
  (for `A_n = ℛ_n = O_{K,S}[w_{1,n}, …, w_{t,n}]` this is `∏_n ℛ_n / 𝒰`).
* `TruncMLCore`: the conclusions of [LD, Lemma 9.6] (`ZilberPinkLowDim.Sec9Draft.TruncML`) that
  the proofs of [LD, Lemmas 9.7, 9.8] use, without the clause "`u_{j,N}, s_{j,N} ∈ K^*` with poles in
  a fixed set `S`", which fails for moving fields. Membership in `K^*` is replaced by membership in
  `(K^sep)^*`. The pole clause is used in [LD] only to bound the heights of Hasse derivatives; that
  bound is isolated as `EntryBound`.
* `EntryBound`: the height bound of the entries of the derivative matrix in the proof of
  [LD, Lemma 9.7] (`ZilberPinkLowDim.Sec9Proofs.CstarSpan.entry_height`), with an arbitrary constant
  in place of the bound `h(D^{(ν)} s) ≤ h(s)`; in the moving setting it comes from `lem:hassevar`.

Author: `arago-opus` (2026-12-30).
-/

universe v w

namespace ZilberPinkCurves.MovingDefs

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec9Draft Filter
open scoped ENNReal

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb] [IsAlgClosed Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (p : ℕ) [Fact p.Prime] [CharP Kb p] (w : ℕ) (U : Ultrafilter ℕ) (M : ℕ → ℝ)

/-- `∏_n A_n / 𝒰` inside `𝒦`. -/
def seqIn (A : ℕ → Set Kb) : Set (Kst (Kb := Kb) U) :=
  {x | ∃ a : ℕ → Kb, x = Ultraproduct.mk U _ a ∧ ∀ᶠ n in (U : Filter ℕ), a n ∈ A n}

variable (G : ProdModule Fq Kb)

/-- The conclusions of [LD, Lemma 9.6] used by the proofs of [LD, Lemmas 9.7, 9.8], for data
`Y_j`, `c_{j,a}`: `TruncML` without its pole clause, with `K^*` replaced by `(K^sep)^*`. -/
def TruncMLCore (K : IntermediateField (RatFunc Fq) Kb) (D : HasseStr ℤ (Ksep K))
    (Zc : Fin G.cd.ℓ → ℤ → Kb) (x : Fin G.n → Kst (Kb := Kb) U)
    (Y : Fin G.n → Kst (Kb := Kb) U) (c : Fin G.n → ℕ → Kst (Kb := Kb) U) : Prop :=
  let z : Fin G.n → ℤ → Kb := fun j => Zc (G.cd.cls j)
  let u : Fin G.n → ℕ → Kst (Kb := Kb) U :=
    fun j N => uTrunc p w U G (AlgEquiv.refl : Kb ≃ₐ[K] Kb) z c Y j N
  -- data
  (∀ j, Y j ∈ upowOf U (Ksep K : Set Kb) ∧ hgt (Fq := Fq) U M (Y j) < ⊤) ∧
  (∀ j a, c j a ∈ upowOf U (Ksep K : Set Kb) ∧ hgt (Fq := Fq) U M (c j a) = 0) ∧
  -- (i), without the pole clause
  (∀ j N, u j N ∈ upowOf U (Ksep K : Set Kb) ∧ x j - u j N ∈ upowOf U (Ksep K : Set Kb)) ∧
  (∀ j N, hgt (Fq := Fq) U M (x j - u j N) ≤
    hgt (Fq := Fq) U M (Y j) * ((Fintype.card Fq : ℝ≥0∞) ^ N)⁻¹ / ((Fintype.card Fq : ℝ≥0∞) - 1)) ∧
  -- (ii)
  (∀ j a i, qz p w U (-(i : ℤ)) (c j a) ∈ Cstar U K D) ∧
  (∀ j (e : ℕ), qz p w U (-(e : ℤ)) (Y j) ∈ Cstar U K D) ∧
  (∀ j N, ∃ γ : ℕ → Kst (Kb := Kb) U, (∀ i, γ i ∈ Cstar U K D) ∧
    u j N = ∑ i ∈ Finset.range (N + 1), γ i * dg U (z j (-(i : ℤ)))) ∧
  -- (iii)
  ∀ σ : Kb ≃ₐ[K] Kb, IsWeilDeg Fq σ 0 →
    (∀ j N, hgt (Fq := Fq) U M (uTrunc p w U G σ z c Y j N) < ⊤) ∧
    ∀ j, TendstoInCompletion (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U
      (fun N => uTrunc p w U G σ z c Y j N)
      (fun _ : Fin 1 => embedL p w (Kst (Kb := Kb) U) (rho p w (z j) σ 0)) (fun _ => x j)

/-- The entries `D^{(ν)}(β 𝔪(s_N, a))` of the derivative matrix in the proof of [LD, Lemma 9.7]
have `𝔥 ≤ C q^{-N}`, with `C` independent of `N`, `ν` and `β ∈ K^sep`. -/
def EntryBound (K : IntermediateField (RatFunc Fq) Kb) (D : HasseStr ℤ (Ksep K))
    (Zc : Fin G.cd.ℓ → ℤ → Kb) (x : Fin G.n → Kst (Kb := Kb) U)
    (Y : Fin G.n → Kst (Kb := Kb) U) (c : Fin G.n → ℕ → Kst (Kb := Kb) U) {t : ℕ} (d₀ : ℕ)
    (a : Fin t → Kst (Kb := Kb) U) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (N ν : ℕ) (β : Kb), β ∈ Ksep K → ∀ m : Fin G.n ⊕ Fin t →₀ ℕ,
    m.degree ≤ d₀ + 1 →
    hgt (Fq := Fq) U M (Sec9Proofs.DetKernel.Dst U K D ν (dg U β * m.prod fun i e =>
      (Sum.elim (fun j => x j - uTrunc p w U G (AlgEquiv.refl : Kb ≃ₐ[K] Kb)
        (fun j => Zc (G.cd.cls j)) c Y j N) a i) ^ e)) ≤
      ENNReal.ofReal (C * (Fintype.card Fq : ℝ) ^ (-(N : ℤ)))

end

end ZilberPinkCurves.MovingDefs
