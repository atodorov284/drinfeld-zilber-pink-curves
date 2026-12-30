module

public import DrinfeldZilberPinkLowDim.Defs
public import DrinfeldZilberPinkLowDim.Infra.SiuDef
public import DrinfeldZilberPinkLowDim.Infra.Sec5Hahn
public import DrinfeldZilberPinkLowDim.Infra.Sec9Defs

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Definitions in the statements

The definitions that Theorem 1.1 and Corollary 1.2 use beyond those of the formalization of the
companion paper on products of dimension at most four (`DrinfeldZilberPinkLowDim.Spec`): the
Carlitz module and its linear forms, and the external hypotheses in the form used. Its
declarations are repeated in `CurvesChallenge.lean`.
-/

universe u v w

namespace ZilberPinkCurves

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5 ZilberPinkLowDim.Sec9Draft Filter
open scoped ENNReal Topology

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]

/-! ## Instances

Named forms of three instances that the definitions below use. Declared as local instances, they
enter the definitions as applications of these lemmas to variables, so that Lean creates no
auxiliary proof constants for them. -/

theorem isDomain_of_field' (F : Type*) [Field F] : IsDomain F := inferInstance

theorem expChar_of_charP' (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] :
    ExpChar F p := inferInstance

theorem isScalarTower_ratFunc' (F K : Type*) [Field F] [Field K] [Algebra (RatFunc F) K] :
    IsScalarTower (RatFunc F) (RatFunc F) K := inferInstance

attribute [local instance high] isDomain_of_field' expChar_of_charP' isScalarTower_ratFunc'

/-! ## Coordinate subgroups -/

section Normal

variable (G : ProdModule Fq Kb)

/-- The coordinate subgroup `G_J × {0}` (the coordinates with `qQ i = false`). -/
def coordJ (qQ : Fin G.n → Bool) : Set (Fin G.n → Kb) := {x | ∀ i, qQ i = true → x i = 0}

end Normal

/-! ## The Carlitz module -/

section Carlitz

variable (Fq Kb)

/-- The Carlitz module `𝒞_T(Z) = θ Z + Z^q` over `k̄`. -/
def carlitz : DrinfeldData Fq Kb where
  s := 1
  s_pos := Nat.one_pos
  r := 1
  r_pos := Nat.one_pos
  κ := fun j => if j = 1 then 1 else 0
  κ_alg := fun j => by
    by_cases h : j = 1
    · simp only [h, ite_true]; exact isAlgebraic_one
    · simp only [h, ite_false]; exact isAlgebraic_zero
  κ_top := by simp
  κ_supp := fun j hj => by
    rcases hj with h | h
    · simp [h]
    · have : j ≠ 1 := (Nat.ne_of_lt h).symm
      simp [this]

variable {Fq Kb}

/-- The linear form `𝒞_{a_1}(x_1) + ⋯ + 𝒞_{a_n}(x_n)` on `𝒞^n`, for `a ∈ A^n`. -/
def carlitzForm {n : ℕ} {C : Type u} [Field C] [Algebra Kb C] (a : Fin n → Polynomial Fq)
    (x : Fin n → C) : C :=
  ∑ i, evalAdd (Fintype.card Fq) (phiAG (carlitz Fq Kb) (a i)) (x i)

end Carlitz

/-! ## The series `ψ_T` in the Frobenius -/

section UltraRows

variable [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (p : ℕ) [Fact p.Prime] [CharP Kb p] (w : ℕ) (U : Ultrafilter ℕ) (M : ℕ → ℝ)
variable (G : ProdModule Fq Kb)

/-- `Φ = ψ_T ∈ k̄((τ_0^{-1}))` for a module `ψ`, written in the `p`-Frobenius: the image of
`ψ_T ∈ k̄((τ^{-1}))` under `a τ^m ↦ a τ_0^{wm}` (the definition of
`ZilberPinkLowDim.Sec9Draft.embedL p w Kb (ZilberPinkLowDim.Sec9Draft.psiSkew p w ψ X)`, unfolded). -/
def PhiL [PerfectRing Kb p] (ψ : DrinfeldData Fq Kb) : LF p Kb :=
  skewOf fun n : ℤ => if (w : ℤ) ∣ n then
    algebraMap Kb Kb ((skewOf (twOfAdd (phiAG ψ Polynomial.X)) : Lk (Kb := Kb) p w).coeff (n / w))
  else 0

end UltraRows

/-! ## External hypotheses -/

section TauMat

variable [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (w : ℕ)

/-- The coefficient `b_k` of `τ_0^k` in `Φ = ψ_T` (`q = p^w`, so `τ = τ_0^w`). -/
def tau0Coeff (ψ : DrinfeldData Fq Kb) (k : ℕ) : Kb :=
  if w ∣ k then ψ.phiCoeffsG (k / w) else 0

/-- The matrix `T` of `τ_0` on `M = K[τ_0]` in the basis `e_k = τ_0^k`, `0 ≤ k < n'`, over `K[t]`:
`τ_0 e_k = e_{k+1}` for `k < n' - 1` and
`τ_0 e_{n'-1} = b_{n'}^{-1}((t - θ) e_0 - ∑_{0<k<n'} b_k e_k)`. -/
def tauMat (ψ : DrinfeldData Fq Kb) (n' : ℕ) : Matrix (Fin n') (Fin n') (Polynomial Kb) :=
  fun a c =>
    if c.val + 1 < n' then (if a.val = c.val + 1 then 1 else 0)
    else Polynomial.C (tau0Coeff w ψ n')⁻¹ *
      (if a.val = 0 then Polynomial.X - Polynomial.C (DenisAxSchanuel.theta Fq Kb)
        else -Polynomial.C (tau0Coeff w ψ a.val))

end TauMat

section SiuProd

variable {K' : Type*} [Field K']

/-- The product `C' × C' ⊆ 𝔸^{n+n}` (first factor on `Fin.castAdd`, second on `Fin.natAdd`). -/
def siuProdSet {n : ℕ} (C' : Set (Fin n → K')) : Set (Fin (n + n) → K') :=
  {x | (fun i => x (Fin.castAdd n i)) ∈ C' ∧ (fun i => x (Fin.natAdd n i)) ∈ C'}

/-- The difference map `μ(v, v') = v' - v` on polynomials. -/
def siuDiffSubst (n : ℕ) : Fin n → MvPolynomial (Fin (n + n)) K' :=
  fun i => MvPolynomial.X (Fin.natAdd n i) - MvPolynomial.X (Fin.castAdd n i)

end SiuProd

section Hyps

variable [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (Fq Kb)

/-- **Zywina, Lemma 2.2(ii), the statement on the centre** (arXiv:1110.4098v1, p. 9): for a module
`ψ` with maximal endomorphism ring, the centre of the algebra `𝔇_ψ` is the closure of the
endomorphisms, that is, every central element is a `τ^{-1}`-adic limit of quotients `f g^{-1}` of
endomorphisms. It is implied by `ZilberPinkLowDim.H_ZywinaNorm`. -/
def H_ZywinaStruct : Prop :=
  ∀ (p w : ℕ) [Fact p.Prime] [CharP Kb p] [PerfectRing Kb p], Fintype.card Fq = p ^ w →
  ∀ (ψ : DrinfeldData Fq Kb) (K : IntermediateField (RatFunc Fq) Kb), ψ.s = 1 → IsMaxOrder ψ →
    FiniteDimensional (RatFunc Fq) K → (∀ j, ψ.κ j ∈ K) →
    (∀ b : ℕ → Kb, IsMorphG ψ ψ b → ∀ j, b j ∈ K) →
    (∀ z : Lk (Kb := Kb) p w, (z ∈ frakD p w ψ ∧ ∀ y ∈ frakD p w ψ, z * y = y * z) ↔
      ∀ N : ℤ, ∃ f g : ℕ → Kb, IsMorphG ψ ψ f ∧ IsMorphG ψ ψ g ∧ g ≠ 0 ∧
        SkewLaurent.OrdGe N (z - addSkew p w f * Ring.inverse (addSkew p w g)))

/-- **Cutkosky's volume inequality on `C' × C'` for functions of `v' - v`** (Cutkosky, J. Algebra
Appl. 14 (2015), Proposition 5.4, in the form `ZilberPinkLowDim.SiuHyp.H_Siu`), for the surfaces
`X = C' × C'` and functions `f_j = g_j(v' - v)`, the only instance that the proof uses. It is implied
by `ZilberPinkLowDim.SiuHyp.H_Siu`. -/
def H_Siu2 : Prop :=
  ∀ (n : ℕ) (C' : Set (Fin n → Kb)) (X : Set (Fin (n + n) → Kb)), X = siuProdSet C' →
    ∀ [Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime],
    IsIrred X → (hX : vdim X = 2) →
    ∀ (g : Fin (vdim X) → MvPolynomial (Fin n) Kb) (f : Fin (vdim X) → MvPolynomial (Fin (n + n)) Kb),
    (∀ j, f j = MvPolynomial.bind₁ (siuDiffSubst n) (g j)) →
    (∀ j, interPH X f {j}ᶜ ≠ ⊤) →
    ∀ (a b : ℕ), 1 ≤ a → ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      ((a : ℝ) ^ vdim X * genDeg X f -
          (a : ℝ) ^ (vdim X - 1) * b * ∑ j, ((interPH X f {j}ᶜ).toNat : ℝ) - δ) *
          (m : ℝ) ^ vdim X ≤
        graphH0 X (fun j => toFun X (f j))
          (fun v => (m : ℤ) * ((a : ℤ) * ∑ j, (ordP v (toFun X (f j)) : ℤ) -
            (b : ℤ) * (ordH X v : ℤ)))

/-- The perfect closure `K^perf` of `K` inside `k̄`. -/
def perfSet (p : ℕ) (K : IntermediateField (RatFunc Fq) Kb) : Set Kb :=
  {c | ∃ m : ℕ, c ^ (p ^ m) ∈ K}

/-- **Zywina's form of the Tate conjecture at infinity** (arXiv:1110.4098v1, Corollary 4.9, with
Theorem 4.8 and Section 4.4, which rest on Tamagawa, RIMS Kôkyûroku 925 (1995), Theorem (2.1),
Stalder, Compositio Math. 146 (2010), Theorems 4.8 and 5.15, and Anderson, Duke Math. J. 53 (1986),
Proposition 4.1.1), in the consequence used. If every `K(t)`-linear `τ_0`-equivariant map
`M_ψ(t) → M_{ψ'}(t)` vanishes (in the bases `e_k = τ_0^k` such a map is `F_0 / g` with `F_0` over
`K[t]` and `g ≠ 0`, and equivariance reads `σ(g) F_0 T_ψ = g T_{ψ'} σ(F_0)`), then every
`R ∈ K^perf((τ_0^{-1}))` with `Φ R = R Φ'` is `0`. -/
def H_ZywinaTateInfKt : Prop :=
  ∀ (p w : ℕ) [Fact p.Prime] [CharP Kb p] [PerfectRing Kb p], Fintype.card Fq = p ^ w →
  ∀ (ψ ψ' : DrinfeldData Fq Kb), ψ.s = 1 → ψ'.s = 1 → ψ.r = ψ'.r →
  ∀ K : IntermediateField (RatFunc Fq) Kb, FiniteDimensional (RatFunc Fq) K →
    (∀ j, ψ.κ j ∈ K) → (∀ j, ψ'.κ j ∈ K) →
    (∀ (F₀ : Matrix (Fin (w * ψ.r)) (Fin (w * ψ.r)) (Polynomial Kb)) (g : Polynomial Kb),
      g ≠ 0 → (∀ a c k, (F₀ a c).coeff k ∈ K) → (∀ k, g.coeff k ∈ K) →
      Polynomial.map (frobenius Kb p) g • (F₀ * tauMat w ψ (w * ψ.r)) =
        g • (tauMat w ψ' (w * ψ.r) * F₀.map (Polynomial.map (frobenius Kb p))) → F₀ = 0) →
    ∀ R : LF p Kb, (∀ k, R.coeff k ∈ perfSet Fq Kb p K) → PhiL p w ψ * R = R * PhiL p w ψ' → R = 0

/-- The hypotheses needed only for products with several isogeny classes: the statement on
Frobenius norms of Zywina (`H_ZywinaNorm`) and `H_ZywinaTateInfKt`. For one isogeny class
(`ℓ ≤ 1`) nothing is assumed. -/
def CrossHyp (G : ProdModule Fq Kb) : Prop :=
  G.cd.ℓ ≤ 1 ∨ (H_ZywinaNorm Fq Kb ∧ H_ZywinaTateInfKt Fq Kb)

end Hyps

end

end ZilberPinkCurves
