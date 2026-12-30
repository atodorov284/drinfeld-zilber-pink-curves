module

public import DrinfeldZilberPinkCurves.Defs

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedVariables false

/-!
# Statement types of `ZilberPinkCurves.Statement` (sorry-free)

For each frozen statement `foo` of `ZilberPinkCurves.Statement` this file defines `FooStmt : Prop`,
its type written as a `∀`-proposition (section variables first, then the binders of `foo`, in the
same order). Proofs import this file, never the specification file: a leaf whose dependencies are
not yet proved proves `foo_of_deps (h₁ : BarStmt Fq Kb) … : FooStmt Fq Kb`, and the wiring
instantiates the hypotheses with the `*_proof` theorems. `Checks/StatementCheck.lean` checks
`example : FooStmt Fq Kb := @foo` for every statement. Generated from `Statement.lean`; regenerate
(and re-run the checks) after any owner change to a frozen statement.
-/

universe u v w z

namespace ZilberPinkCurves

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5 ZilberPinkLowDim.Sec9Draft Filter
open scoped ENNReal Topology

noncomputable section

variable (Fq : Type w) [Field Fq] [Fintype Fq]
variable (Kb : Type v) [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- The type of `zywinaStruct_of_norm` (`ZilberPinkCurves.Statement`). -/
def ZywinastructOfNormStmt : Prop :=
  ∀ (hN : H_ZywinaNorm Fq Kb),
    H_ZywinaStruct Fq Kb

/-- The type of `siu2_of_siu` (`ZilberPinkCurves.Statement`). -/
def Siu2OfSiuStmt : Prop :=
  ∀ (hS : SiuHyp.H_Siu Kb),
    H_Siu2 Kb

/-- The type of `maximal_admissible_ncls` (`ZilberPinkCurves.Statement`). -/
def MaximalAdmissibleNclsStmt : Prop :=
  ∀ (G : ProdModule Fq Kb) (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq),
    ∃ (G' : ProdModule Fq Kb) (h : Fin G'.n → MvPolynomial (Fin G.n) Kb),
      IsNormalized G' ∧ HasMaxOrders G' ∧ IsAdmissible G G' Kb h ∧ G'.cd.ℓ ≤ G.cd.ℓ

/-- The type of `pullback` (`ZilberPinkCurves.Statement`). -/
def PullbackStmt : Prop :=
  ∀ (G : ProdModule Fq Kb) (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (G₁ : ProdModule Fq Kb)
    {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]
    (P : Fin G.n → MvPolynomial (Fin G₁.n) Kb) (hg : IsAdmissible G₁ G C P)
    (Y : Set (Fin G.n → C)) (hY : IsIrred Y),
    ∃ Y' : Set (Fin G₁.n → C), IsComponentOf Y' (polyMap P C ⁻¹' Y) ∧ polyMap P C '' Y' = Y ∧
      optimalPoints G C Y ⊆ polyMap P C '' optimalPoints G₁ C Y'

/-- The type of `normal_form_exists` (`ZilberPinkCurves.Statement`). -/
def NormalFormExistsStmt : Prop :=
  ∀ (G : ProdModule Fq Kb) (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (Cv : Set (Fin G.n → Kb)) (hC : IsIrred Cv) (hd : varDim Cv = 1)
    (huniv : IsSpecialClosure G Kb Set.univ Cv),
    ∃ (G'' : ProdModule Fq Kb) (g : Fin G.n → MvPolynomial (Fin G''.n) Kb) (qQ : Fin G''.n → Bool)
      (γ : Fin G''.n → Kb) (Cv'' : Set (Fin G''.n → Kb)),
      IsNormalFormCurve G'' qQ γ Cv'' ∧ IsALinear G'' G Kb g ∧ IsAdmissible G'' G Kb g ∧
        IsComponentOf Cv'' (polyMap g Kb ⁻¹' Cv) ∧ polyMap g Kb '' Cv'' = Cv ∧
        G''.cd.ℓ ≤ G.cd.ℓ

/-- The type of `nfrel` (`ZilberPinkCurves.Statement`). -/
def NfrelStmt : Prop :=
  ∀ (G : ProdModule Fq Kb) (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (qQ : Fin G.n → Bool)
    (γ : Fin G.n → Kb) (Cv : Set (Fin G.n → Kb)) (hnf : IsNormalFormCurve G qQ γ Cv),
    (∀ x ∈ optimalPoints G Kb Cv, specialDim G Kb {x} + 2 ≤ G.n ∧
      (∀ (lam : Fin G.cd.ℓ), ∀ c ∈ torsRel G Kb lam x,
        (∀ j : G.Idx lam, qQ j.1 = false → c j = 0) → c = 0) ∧
      sTot G Kb x ≤ jDim G qQ) ∧
    (jDim G qQ ≤ 1 → optimalPoints G Kb Cv = ∅) ∧
    ∀ x ∈ Cv, specialDim G Kb {x} + 2 ≤ G.n → x ∈ optimalPoints G Kb Cv

/-- The type of `nf_finite` (`ZilberPinkCurves.Statement`). -/
def NfFiniteStmt : Prop :=
  ∀ (G : ProdModule Fq Kb) {Ki : Type z} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
    [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]
    (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hSiu : H_Siu2 Kb) (hPR : H_PinkRutsche Fq Kb)
    (hBG : H_BosserGalateau Fq Kb) (hBK : H_BinyaminiKato Fq Ki) (hZO : H_ZywinaOpen Fq Kb)
    (hZS : H_ZywinaStruct Fq Kb) (hcross : CrossHyp Fq Kb G) (qQ : Fin G.n → Bool)
    (γ : Fin G.n → Kb) (Cv : Set (Fin G.n → Kb)) (hnf : IsNormalFormCurve G qQ γ Cv),
    (optimalPoints G Kb Cv).Finite

/-- The type of `curves_finite` (`ZilberPinkCurves.Statement`). -/
def CurvesFiniteStmt : Prop :=
  ∀ (G : ProdModule Fq Kb) {Ki : Type z} [NormedField Ki] [IsUltrametricDist Ki]
    [Algebra (RatFunc Fq) Ki] [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]
    (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hSiu : H_Siu2 Kb) (hPR : H_PinkRutsche Fq Kb)
    (hBG : H_BosserGalateau Fq Kb) (hBK : H_BinyaminiKato Fq Ki) (hZO : H_ZywinaOpen Fq Kb)
    (hZS : H_ZywinaStruct Fq Kb) (hcross : CrossHyp Fq Kb G) (Cv : Set (Fin G.n → Kb))
    (hC : IsIrred Cv) (hd : varDim Cv = 1),
    (optimalSet G Kb Cv).Finite

/-- The type of `openmap` (`ZilberPinkCurves.Statement`). -/
def OpenmapStmt : Prop :=
  ∀ (𝕂 : Type z) [NontriviallyNormedField 𝕂] [IsUltrametricDist 𝕂] [CompleteSpace 𝕂]
    [IsAlgClosed 𝕂] (d : ℕ) (F : Fin d → MvPowerSeries (Fin d) 𝕂)
    (FN : ℕ → Fin d → MvPowerSeries (Fin d) 𝕂)
    (hF : ∀ i, MvPowerSeries.IsRestricted (fun _ => (1 : ℝ)) (F i))
    (hFN : ∀ N i, MvPowerSeries.IsRestricted (fun _ => (1 : ℝ)) (FN N i))
    (h0 : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (h0N : ∀ N i, MvPowerSeries.constantCoeff (FN N i) = 0)
    (hzero : ∀ z : Fin d → 𝕂, (∀ i, ‖z i‖ ≤ 1) → (∀ i, evalPS (F i) z = 0) → z = 0)
    (hconv : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ i e,
      ‖MvPowerSeries.coeff e (FN N i) - MvPowerSeries.coeff e (F i)‖ ≤ ε),
    ∃ ε : 𝕂, ε ≠ 0 ∧ ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ t : Fin d → 𝕂, (∀ i, ‖t i‖ ≤ 1) →
      ∃ z : Fin d → 𝕂, (∀ i, ‖z i‖ ≤ 1) ∧ ∀ i, evalPS (FN N i) z = ε * t i

/-- The type of `pos` (`ZilberPinkCurves.Statement`). -/
def PosStmt : Prop :=
  ∀ (G : ProdModule Fq Kb) {Ki : Type z} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
    [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]
    (hG : IsNormalized G) (hmax : HasMaxOrders G) (X : Set (Fin G.n → Kb)) (hX : IsIrred X)
    (d : ℕ) (hd : vdim X = d) (hd1 : 1 ≤ d) {s : ℕ} (blk : Fin s → Fin G.cd.ℓ)
    (b : ∀ k, G.Idx (blk k) → Einf G (blk k)) (L : Fin G.n → MvPowerSeries (Fin d) Ki)
    (hL : LogChart G Ki X d L)
    (hfib : ∀ c : Fin s → Ki, {z | z ∈ unitBall Ki d ∧
      ∀ k, ∑ j, iotaE G Ki (blk k) (b k j) * evalPS (L j.1) z = c k}.Finite),
    ∃ I : Finset (Fin s), I.card = d ∧
      0 < deltaExt G G.cd.cls X (ι := I) (fun k => blk k.1) (fun k => b k.1)

/-- The type of `posall` (`ZilberPinkCurves.Statement`). -/
def PosallStmt : Prop :=
  ∀ (G : ProdModule Fq Kb) (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (X : Set (Fin G.n → Kb)) (hX : IsIrred X) (hd : 1 ≤ varDim X)
    (s : ℕ),
    Pos G X s

/-- The type of `offan_a` (`ZilberPinkCurves.Statement`). -/
def OffanAStmt : Prop :=
  ∀ (G : ProdModule Fq Kb) (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hSiu : SiuHyp.H_Siu Kb)
    (hG : IsNormalized G) (hmax : HasMaxOrders G) (X : Set (Fin G.n → Kb)) (hX : IsIrred X)
    (s : ℕ),
    ∃ B : ℝ, ∀ x ∈ X \ anLocus G Kb s X, specialDim G Kb {x} + s ≤ G.n →
      hhat G x ≤ B

/-- The type of `offan_b` (`ZilberPinkCurves.Statement`). -/
def OffanBStmt : Prop :=
  ∀ (G : ProdModule Fq Kb) {Ki : Type z} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
    [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]
    (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hSiu : SiuHyp.H_Siu Kb)
    (hPR : H_PinkRutsche Fq Kb) (hBG : H_BosserGalateau Fq Kb) (hBK : H_BinyaminiKato Fq Ki)
    (hG : IsNormalized G) (hmax : HasMaxOrders G) (X : Set (Fin G.n → Kb)) (hX : IsIrred X),
    {x | x ∈ optimalPoints G Kb X ∧ x ∉ anLocus G Kb (G.n - specialDim G Kb {x}) X}.Finite

/-- The type of `gammanorm` (`ZilberPinkCurves.Statement`). -/
def GammanormStmt : Prop :=
  ∀ (G : ProdModule Fq Kb) (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (qQ : Fin G.n → Bool)
    (γ : Fin G.n → Kb) (Cv : Set (Fin G.n → Kb)) (hnf : IsNormalFormCurve G qQ γ Cv),
    ∃ c : ℝ, 0 < c ∧ ∀ (lam : Fin G.cd.ℓ) (b : G.Idx lam → Einf G lam), IsQRow G qQ b →
      (c * rowNorm G b) ^ (G.cd.ψ lam).r ≤ rowHtInf G lam b γ

/-- The type of `logalg` (`ZilberPinkCurves.Statement`). -/
def LogalgStmt : Prop :=
  ∀ (G : ProdModule Fq Kb) {Ki : Type z} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
    [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]
    (γ : Fin G.n → Kb) (z : Fin G.n → Ki) (hz : G.expPt Ki z = fun i => algebraMap Kb Ki (γ i)),
    IsOverFiniteKinf Fq Ki (Set.range z)

/-- The type of `bh_finite` (`ZilberPinkCurves.Statement`). -/
def BhFiniteStmt : Prop :=
  ∀ (G : ProdModule Fq Kb) {Ki : Type z} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
    [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]
    (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hPR : H_PinkRutsche Fq Kb)
    (hBG : H_BosserGalateau Fq Kb) (hBK : H_BinyaminiKato Fq Ki) (qQ : Fin G.n → Bool)
    (γ : Fin G.n → Kb) (Cv : Set (Fin G.n → Kb)) (hnf : IsNormalFormCurve G qQ γ Cv) (h₀ : ℝ),
    {x | x ∈ optimalPoints G Kb Cv ∧ hhat G x ≤ h₀}.Finite

/-- The type of `curveheight` (`ZilberPinkCurves.Statement`). -/
def CurveheightStmt : Prop :=
  ∀ (G : ProdModule Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G) (Γ : Set (Fin G.n → Kb))
    (hΓ : IsIrred Γ) (hd : varDim Γ = 1) (U : Ultrafilter ℕ) (M : ℕ → ℝ) (hU : UltraSetting U M)
    (wq : ℕ → Fin G.n → Kb) (hw : ∀ i, wq i ∈ Γ)
    (hbd : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ i, c₁ * M i ≤ hhat G (wq i) ∧ hhat G (wq i) ≤ c₂ * M i),
    ∃ cU : ℝ, 0 < cU ∧
      (∀ (lam : Fin G.cd.ℓ) (b : G.Idx lam → Einf G lam),
        Tendsto (fun i => rowHtInf G lam b (wq i) / M i) (U : Filter ℕ)
          (𝓝 (cU * deltaExt G G.cd.cls Γ (ι := Unit) (fun _ => lam) (fun _ => b)))) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ (lam : Fin G.cd.ℓ) (b : G.Idx lam → Einf G lam),
        c * distInfC G (constSubC G Γ lam) b ^ (G.cd.ψ lam).r ≤
          cU * deltaExt G G.cd.cls Γ (ι := Unit) (fun _ => lam) (fun _ => b)

/-- The type of `commutant` (`ZilberPinkCurves.Statement`). -/
def CommutantStmt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [CharP Kb p] [PerfectRing Kb p] (w : ℕ) (G : ProdModule Fq Kb) (hZO : H_ZywinaOpen Fq Kb) (hZS : H_ZywinaStruct Fq Kb)
    (hq : Fintype.card Fq = p ^ w) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K) (lam : Fin G.cd.ℓ)
    (Z : ℤ → Kb) (hZ : IsAdmissibleSeries (G.cd.ψ lam) K Z)
    (K'' : IntermediateField (RatFunc Fq) Kb) (hKK : K ≤ K'') (hK'' : FiniteDimensional (RatFunc Fq) K'')
    (R : LF p Kb)
    (hcomm : ∀ σ : Kb ≃ₐ[K''] Kb, IsWeilDeg Fq σ 0 →
      R * embedL p w Kb (rho p w Z σ 0) = embedL p w Kb (rho p w Z σ 0) * R),
    ∃ x : Einf G lam, R = embedL p w Kb (skewOf (thetaCoeff G x))

/-- The type of `crossblock` (`ZilberPinkCurves.Statement`). -/
def CrossblockStmt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [CharP Kb p] [PerfectRing Kb p] (w : ℕ) (G : ProdModule Fq Kb) (hZO : H_ZywinaOpen Fq Kb) (hcross : CrossHyp Fq Kb G)
    (hq : Fintype.card Fq = p ^ w) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (Zc : Fin G.cd.ℓ → ℤ → Kb) (hZc : ∀ lam, IsAdmissibleSeries (G.cd.ψ lam) K (Zc lam))
    (K'' : IntermediateField (RatFunc Fq) Kb) (hKK : K ≤ K'') (hK'' : FiniteDimensional (RatFunc Fq) K'')
    (i j : Fin G.n) (hij : G.cd.cls i ≠ G.cd.cls j) (R : LF p Kb)
    (hRK : ∀ k, R.coeff k ∈ perfSet Fq Kb p K)
    (hcomm : ∀ σ : Kb ≃ₐ[K''] Kb, IsWeilDeg Fq σ 0 →
      R * embedL p w Kb (rho p w (Zc (G.cd.cls j)) σ 0) =
        embedL p w Kb (rho p w (Zc (G.cd.cls i)) σ 0) * R),
    R = 0

/-- The type of `homkt` (`ZilberPinkCurves.Statement`). -/
def HomktStmt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [CharP Kb p] [PerfectRing Kb p] (w : ℕ) (G : ProdModule Fq Kb) (hq : Fintype.card Fq = p ^ w) (hG : IsNormalized G) (i j : Fin G.n)
    (hij : G.cd.cls i ≠ G.cd.cls j)
    (hr : (G.cd.ψ (G.cd.cls i)).r = (G.cd.ψ (G.cd.cls j)).r) (n' : ℕ)
    (hn' : n' = w * (G.cd.ψ (G.cd.cls i)).r)
    (F₀ : Matrix (Fin n') (Fin n') (Polynomial Kb)) (g : Polynomial Kb) (hg : g ≠ 0)
    (heq : Polynomial.map (frobenius Kb p) g • (F₀ * tauMat w (G.cd.ψ (G.cd.cls i)) n') =
      g • (tauMat w (G.cd.ψ (G.cd.cls j)) n' * F₀.map (Polynomial.map (frobenius Kb p)))),
    F₀ = 0

/-- The type of `indep` (`ZilberPinkCurves.Statement`). -/
def IndepStmt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [CharP Kb p] [PerfectRing Kb p] (w : ℕ) (G : ProdModule Fq Kb) (hZO : H_ZywinaOpen Fq Kb) (hZS : H_ZywinaStruct Fq Kb)
    (hcross : CrossHyp Fq Kb G) (hq : Fintype.card Fq = p ^ w) (U : Ultrafilter ℕ) (M : ℕ → ℝ)
    (hU : UltraSetting U M) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    {ι : Type} [Fintype ι] (blk : ι → Fin G.cd.ℓ) (Λ : ι → Set Kb)
    (hΛ : ∀ l, IsFGPsiModuleIn (G.cd.ψ (blk l)) K (Λ l))
    (x : ι → Kst (Kb := Kb) U) (hx : ∀ l, x l ∈ upowOf U (Λ l))
    (hxh : ∀ l, hgt (Fq := Fq) U M (x l) < ⊤)
    (hind : ∀ (lam : Fin G.cd.ℓ) (c : {l // blk l = lam} → Einf G lam),
      IsZeroInCompl (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U
        (fun l => if h : blk l = lam then thetaL p w U G (c ⟨l, h⟩) else 0) x → c = 0),
    ∀ R : ι → LL p U (Kb := Kb), (∀ l, IsInDL p U (R l)) →
      IsZeroInCompl (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U R x → R = 0

/-- The type of `bd` (`ZilberPinkCurves.Statement`). -/
def BdStmt : Prop :=
  ∀ (G : ProdModule Fq Kb) {Ki : Type z} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
    [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]
    (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hSiu : H_Siu2 Kb) (hPR : H_PinkRutsche Fq Kb)
    (hBG : H_BosserGalateau Fq Kb) (hBK : H_BinyaminiKato Fq Ki) (hZO : H_ZywinaOpen Fq Kb)
    (hZS : H_ZywinaStruct Fq Kb) (hcross : CrossHyp Fq Kb G) (qQ : Fin G.n → Bool)
    (γ : Fin G.n → Kb) (Cv : Set (Fin G.n → Kb)) (hnf : IsNormalFormCurve G qQ γ Cv)
    (hj : 2 ≤ jDim G qQ) (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (hCK : IsDefinedOver K Cv) (hγK : ∀ i, γ i ∈ K),
    ∃ D : ℕ, ∀ x ∈ optimalPoints G Kb Cv, fullDeg K x ≤ D

/-- The type of `limit` (`ZilberPinkCurves.Statement`). -/
def LimitStmt : Prop :=
  ∀ (G : ProdModule Fq Kb) (p : ℕ) [Fact p.Prime] [CharP Kb p] [PerfectRing Kb p] (w : ℕ) (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hZO : H_ZywinaOpen Fq Kb)
    (hZS : H_ZywinaStruct Fq Kb) (hcross : CrossHyp Fq Kb G) (hq : Fintype.card Fq = p ^ w)
    (qQ : Fin G.n → Bool) (γ : Fin G.n → Kb) (Cv : Set (Fin G.n → Kb))
    (K : IntermediateField (RatFunc Fq) Kb) (U : Ultrafilter ℕ) (M : ℕ → ℝ)
    (x : ℕ → Fin G.n → Kb) (S : Fin G.cd.ℓ → ℕ) (hbd : BDSetting G qQ γ Cv K U M x S),
    ∃ (A : ∀ lam, Fin (S lam) → G.Idx lam → Einf G lam) (xs : (Σ lam, Fin (S lam)) → ℕ → Kb)
      (T : ∀ lam, Finset (G.Idx lam → Kb)),
      (∀ lam a, IsJRow G qQ (A lam a)) ∧
      (∀ lam, ∃ e : Fin (S lam) ↪ G.Idx lam, (∀ b, qQ (e b).1 = false) ∧
        ∀ a b, A lam a (e b) = if a = b then 1 else 0) ∧
      (∀ lam, ∀ c ∈ T lam, ∀ j, c j ∈ endDiffs (G.cd.ψ lam)) ∧
      (∀ l i, xs l i ∈
        psiSpan (G.cd.ψ l.1) ((fun c => rowEvalB G G.cd.cls c γ) '' (T l.1 : Set (G.Idx l.1 → Kb)))) ∧
      (∀ l, hgtSeq (Fq := Fq) U M (xs l) < ⊤) ∧
      (∀ (σ : ℕ → (Kb ≃ₐ[K] Kb)) (l : Σ lam, Fin (S lam)),
        RowEqU p w U M G (A l.1 l.2) (fun i => fun j => σ i (x i j)) (xs l)) ∧
      ∀ R : (Σ lam, Fin (S lam)) → LL p U (Kb := Kb), (∀ l, IsInDL p U (R l)) →
        IsZeroInCompl (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U R
          (fun l => uSeq U (xs l)) → R = 0

/-- The type of `quotient` (`ZilberPinkCurves.Statement`). -/
def QuotientStmt : Prop :=
  ∀ (G : ProdModule Fq Kb) (p : ℕ) [Fact p.Prime] [CharP Kb p] [PerfectRing Kb p] (w : ℕ) {Ki : Type z} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
    [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]
    (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hq : Fintype.card Fq = p ^ w)
    (qQ : Fin G.n → Bool) (γ : Fin G.n → Kb) (Cv : Set (Fin G.n → Kb))
    (K : IntermediateField (RatFunc Fq) Kb) (U : Ultrafilter ℕ) (M : ℕ → ℝ)
    (x : ℕ → Fin G.n → Kb) (S : Fin G.cd.ℓ → ℕ) (hbd : BDSetting G qQ γ Cv K U M x S)
    (A : ∀ lam, Fin (S lam) → G.Idx lam → Einf G lam) (xs : (Σ lam, Fin (S lam)) → ℕ → Kb)
    (hAJ : ∀ lam a, IsJRow G qQ (A lam a))
    (hAid : ∀ lam, ∃ e : Fin (S lam) ↪ G.Idx lam, (∀ b, qQ (e b).1 = false) ∧
        ∀ a b, A lam a (e b) = if a = b then 1 else 0)
    (hxs : ∀ l, hgtSeq (Fq := Fq) U M (xs l) < ⊤)
    (hAu : ∀ (σ : ℕ → (Kb ≃ₐ[K] Kb)) (l : Σ lam, Fin (S lam)),
        RowEqU p w U M G (A l.1 l.2) (fun i => fun j => σ i (x i j)) (xs l))
    (hD : ∀ R : (Σ lam, Fin (S lam)) → LL p U (Kb := Kb), (∀ l, IsInDL p U (R l)) →
        IsZeroInCompl (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U R
          (fun l => uSeq U (xs l)) → R = 0),
    ∃ (G' : ProdModule Fq Kb) (π : Fin G'.n → MvPolynomial (Fin G.n) Kb)
      (blk' : (Σ lam, Fin (S lam)) → Fin G'.cd.ℓ) (A' : ∀ l, G'.Idx (blk' l) → Einf G' (blk' l)),
      IsQuotData G p w U M Ki qQ Cv K x S xs G' π blk' A'

/-- The type of `diffpos` (`ZilberPinkCurves.Statement`). -/
def DiffposStmt : Prop :=
  ∀ {Ki : Type z} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
    [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]
    (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (G' : ProdModule Fq Kb) (hG' : IsNormalized G')
    (hmax' : HasMaxOrders G') (C' : Set (Fin G'.n → Kb)) (hC' : IsIrred C') (hd : varDim C' = 1)
    (hJ : ∀ R : G'.RelSys, R.IsClosureOf Kb C' → R.specialSet Kb = Set.univ)
    (hD2 : varDim (diffVar C') = 2) {ι : Type} [Fintype ι] (h2 : 2 ≤ Fintype.card ι)
    (blk' : ι → Fin G'.cd.ℓ) (A' : ∀ l, G'.Idx (blk' l) → Einf G' (blk' l))
    (hrank : LinearIndependent Ki (fun l => iotaRow G' Ki (A' l)))
    (hker : ∀ R : G'.RelSys, (∀ v ∈ R.lieSet (C := Ki), ∀ l, ∑ j, iotaRow G' Ki (A' l) j * v j = 0) →
      R.dim = 0),
    ∃ I : Finset ι, I.card = 2 ∧
      0 < deltaExt G' G'.cd.cls (diffVar C') (ι := I) (fun l => blk' l.1) (fun l => A' l.1)

/-- The type of `rigid_pairs` (`ZilberPinkCurves.Statement`). -/
def RigidPairsStmt : Prop :=
  ∀ (G : ProdModule Fq Kb) (p : ℕ) [Fact p.Prime] [CharP Kb p] [PerfectRing Kb p] (w : ℕ) {Ki : Type z} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
    [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]
    (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hSiu : H_Siu2 Kb) (hq : Fintype.card Fq = p ^ w)
    (qQ : Fin G.n → Bool) (γ : Fin G.n → Kb) (Cv : Set (Fin G.n → Kb))
    (K : IntermediateField (RatFunc Fq) Kb) (U : Ultrafilter ℕ) (M : ℕ → ℝ)
    (x : ℕ → Fin G.n → Kb) (S : Fin G.cd.ℓ → ℕ) (hbd : BDSetting G qQ γ Cv K U M x S)
    (xs : (Σ lam, Fin (S lam)) → ℕ → Kb) (hxs : ∀ l, hgtSeq (Fq := Fq) U M (xs l) < ⊤)
    (G' : ProdModule Fq Kb) (π : Fin G'.n → MvPolynomial (Fin G.n) Kb)
    (blk' : (Σ lam, Fin (S lam)) → Fin G'.cd.ℓ) (A' : ∀ l, G'.Idx (blk' l) → Einf G' (blk' l))
    (hQ : IsQuotData G p w U M Ki qQ Cv K x S xs G' π blk' A')
    (σ : ℕ → (Kb ≃ₐ[K] Kb)),
    ∃ c ∈ stabSet (zarCl (polyMap π Kb '' Cv)),
      ∀ᶠ i in (U : Filter ℕ), polyMap π Kb (fun j => σ i (x i j)) - polyMap π Kb (x i) = c

/-- The type of `reduced` (`ZilberPinkCurves.Statement`). -/
def ReducedStmt : Prop :=
  ∀ (G : ProdModule Fq Kb) (lam : Fin G.cd.ℓ) (t : ℕ),
    ∃ (C : ℝ) (a₀ : Polynomial Fq), a₀ ≠ 0 ∧ ∀ P : AddSubgroup (Fin t → Einf G lam),
      (∀ c ∈ intE G lam, ∀ v ∈ P, coeE G c • v ∈ P) →
      (∃ r : ℝ, 0 < r ∧ ∀ v ∈ P, v ≠ 0 → r ≤ ‖v‖) →
      (∃ R : ℝ, ∀ y : Fin t → Einf G lam, ∃ v ∈ P, ‖y - v‖ ≤ R) →
      ∃ wv : Fin t → (Fin t → Einf G lam), (∀ l, wv l ∈ P) ∧ LinearIndependent (Einf G lam) wv ∧
        (∀ v ∈ P, ∃ b : Fin t → G.E lam, (∀ l, b l ∈ intE G lam) ∧
          polyEinf G lam a₀ • v = ∑ l, coeE G (b l) • wv l) ∧
        ∀ c : Fin t → Einf G lam, (⨆ l, ‖c l‖ * ‖wv l‖) ≤ C * ‖∑ l, c l • wv l‖

/-- The type of `reduced_cor` (`ZilberPinkCurves.Statement`). -/
def ReducedCorStmt : Prop :=
  ∀ (G : ProdModule Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G) (lam : Fin G.cd.ℓ) (m : ℕ),
    ∃ (C' : ℝ) (a₀ : Polynomial Fq), a₀ ≠ 0 ∧ ∀ S : Finset Kb, S.card ≤ m →
      ∃ (t : ℕ) (wv : Fin t → Kb),
      (∀ l, wv l ∈ bSpan G lam S) ∧
      (∀ b : Fin t → Kb, (∀ l, b l ∈ endDiffs (G.cd.ψ lam)) →
        IsTorsionPt (C := Kb) (G.cd.ψ lam) (∑ l, psiEnd G lam (b l) (wv l)) → b = 0) ∧
      (∀ z ∈ bSpan G lam S, ∃ b : Fin t → Kb, (∀ l, b l ∈ endDiffs (G.cd.ψ lam)) ∧
        IsTorsionPt (C := Kb) (G.cd.ψ lam)
          (psiAct (G.cd.ψ lam) a₀ z - ∑ l, psiEnd G lam (b l) (wv l))) ∧
      ∀ b : Fin t → Kb, (∀ l, b l ∈ endDiffs (G.cd.ψ lam)) →
        (⨆ l, absE (G.E lam) (b l) ^ (G.cd.ψ lam).r * hhatBlock G lam (wv l)) ≤
          C' * hhatBlock G lam (∑ l, psiEnd G lam (b l) (wv l))

/-- The type of `hassevar` (`ZilberPinkCurves.Statement`). -/
def HassevarStmt : Prop :=
  ∀ (D₀ : ℕ) (hD₀ : 1 ≤ D₀),
    ∃ cD : ℝ, ∀ (K : IntermediateField (RatFunc Fq) Kb) (_hKf : FiniteDimensional (RatFunc Fq) K)
      (t₀ : Kb) (ht₀ : IsSeparating Fq K t₀) (D : HasseStr ℤ (Ksep K))
      (_hD : D.IsTaylor (algebraMap K (Ksep K) ⟨t₀, ht₀.1⟩)) (S : Finset (ValuationSubring K))
      (_hS : ∀ O : ValuationSubring K, O ≠ ⊤ → O ∉ S → (⟨t₀, ht₀.1⟩ : K) ∈ O) (t ν : ℕ),
      1 ≤ t → ∃ B : ℝ, ∀ wv : Fin t → Kb, (∀ l, wv l ∈ Ksep K) → fullDeg K wv ≤ D₀ →
        ∀ z ∈ okSAdj K S wv,
          projHeight Fq (fun k : Fin (ν + 1) => hasseKb K D k z) ≤
            cD * ZilberPink.Infra.FFHeight.stdHeight Fq Kb z +
              B * (1 + ∑ l, ZilberPink.Infra.FFHeight.stdHeight Fq Kb (wv l))

/-- The type of `moving` (`ZilberPinkCurves.Statement`). -/
def MovingStmt : Prop :=
  ∀ (G : ProdModule Fq Kb) (p : ℕ) [Fact p.Prime] [CharP Kb p] (w : ℕ) (hZO : H_ZywinaOpen Fq Kb) (hZS : H_ZywinaStruct Fq Kb)
    (hZN : G.cd.ℓ ≤ 1 ∨ H_ZywinaNorm Fq Kb) (hq : Fintype.card Fq = p ^ w)
    (U : Ultrafilter ℕ) (M : ℕ → ℝ) (hU : UltraSetting U M)
    (hG : IsNormalized G) (hmax : HasMaxOrders G) (K : IntermediateField (RatFunc Fq) Kb)
    (hK : IsGoodField G K) (t₀ : Kb) (ht₀ : IsSeparating Fq K t₀) (D : HasseStr ℤ (Ksep K))
    (hD : D.IsTaylor (algebraMap K (Ksep K) ⟨t₀, ht₀.1⟩)) (S : Finset (ValuationSubring K))
    (hS : ∀ O : ValuationSubring K, O ≠ ⊤ → O ∉ S → (⟨t₀, ht₀.1⟩ : K) ∈ O)
    (D₀ t : ℕ) (wv : Fin t → ℕ → Kb) (hw : ∀ l n, wv l n ∈ Ksep K)
    (hdeg : ∀ n, fullDeg K (fun l => wv l n) ≤ D₀)
    (hwh : ∀ l, Tendsto (fun n => ZilberPink.Infra.FFHeight.stdHeight Fq Kb (wv l n) / M n) atTop
      (𝓝 0))
    (Bc : ℝ),
    ∃ κ : ℕ → ℕ, Tendsto κ atTop atTop ∧ ∀ k : ℕ → ℕ, Tendsto k atTop atTop → (∀ n, k n ≤ κ n) →
      ∀ yv rv : Fin G.n → ℕ → Kb,
        (∀ j n, yv j n ∈ okSAdj K S (fun l => wv l n) ∧ rv j n ∈ okSAdj K S (fun l => wv l n)) →
        (∀ j, Tendsto (fun n => ZilberPink.Infra.FFHeight.stdHeight Fq Kb (rv j n) / M n) atTop
          (𝓝 0)) →
        (∀ j n, (Fintype.card Fq : ℝ) ^ ((G.cd.ψ (G.cd.cls j)).r * k n) *
          ZilberPink.Infra.FFHeight.stdHeight Fq Kb (yv j n) ≤ Bc * M n) →
        let xv : Fin G.n → Kst (Kb := Kb) U := fun j => uSeq U (fun n =>
          evalAdd (Fintype.card Fq) (phiAG (G.cd.ψ (G.cd.cls j)) (Polynomial.X ^ k n)) (yv j n) +
            rv j n)
        (∀ (lam : Fin G.cd.ℓ) (e : G.Idx lam → ℕ → Kb),
          (∀ j, IsMorphG (G.cd.ψ lam) (G.cd.ψ lam) (e j)) →
          hgt (Fq := Fq) U M (∑ j, evalAdd (Fintype.card Fq) (e j) (xv j.1)) = 0 → ∀ j, e j = 0) →
        ∀ P : MvPolynomial (Fin G.n) (Kst (Kb := Kb) U),
          (∀ m, ∃ a : ℕ → Kb, P.coeff m = uSeq U a ∧ ∀ n, a n ∈ okSAdj K S (fun l => wv l n)) →
          (∀ m, hgt (Fq := Fq) U M (P.coeff m) = 0) → P ≠ 0 → MvPolynomial.eval xv P ≠ 0

/-- The type of `bdfin` (`ZilberPinkCurves.Statement`). -/
def BdfinStmt : Prop :=
  ∀ (G : ProdModule Fq Kb) (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hZO : H_ZywinaOpen Fq Kb)
    (hZS : H_ZywinaStruct Fq Kb) (hZN : G.cd.ℓ ≤ 1 ∨ H_ZywinaNorm Fq Kb) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (Cv : Set (Fin G.n → Kb)) (hC : IsIrred Cv) (hd : varDim Cv = 1) (hCK : IsDefinedOver K Cv)
    (D₀ : ℕ),
    {x | x ∈ optimalPoints G Kb Cv ∧ fullDeg K x ≤ D₀}.Finite

/-- The type of `omega_finite` (`ZilberPinkCurves.Statement`). -/
def OmegaFiniteStmt : Prop :=
  ∀ {Ki : Type z} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki] [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki] (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (hPv : H_Pink.{v} Fq)
    (hTv : H_Tate.{v} Fq) (hSiu : H_Siu2 Kb) (hPR : H_PinkRutsche Fq Kb)
    (hBG : H_BosserGalateau Fq Kb) (hBK : H_BinyaminiKato Fq Ki) (hZO : H_ZywinaOpen Fq Kb)
    (hZS : H_ZywinaStruct Fq Kb) (G : ProdModule Fq Kb) (hcross : CrossHyp Fq Kb G)
    (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (Cv : Set (Fin G.n → C))
    (hC : IsIrred Cv) (hd : varDim Cv = 1),
    (optimalSet G C Cv).Finite

/-- The type of `main` (`ZilberPinkCurves.Statement`). -/
def MainStmt : Prop :=
  ∀ {Ki : Type z} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki] [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki] (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (hPv : H_Pink.{v} Fq)
    (hTv : H_Tate.{v} Fq) (hSiu : H_Siu2 Kb) (hPR : H_PinkRutsche Fq Kb)
    (hBG : H_BosserGalateau Fq Kb) (hBK : H_BinyaminiKato Fq Ki) (hZO : H_ZywinaOpen Fq Kb)
    (hZS : H_ZywinaStruct Fq Kb) (G : ProdModule Fq Kb) (hcross : CrossHyp Fq Kb G)
    (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (Cv : Set (Fin G.n → C))
    (hC : IsIrred Cv) (hd : varDim Cv = 1) (Q : Set (Fin G.n → C)) (hQ : IsSpecialVar G C Q)
    (hCQ : Cv ⊆ Q),
    {W | IsMaxAtypical G C Q Cv W}.Finite

/-- The type of `carlitz_power` (`ZilberPinkCurves.Statement`). -/
def CarlitzPowerStmt : Prop :=
  ∀ (n : ℕ),
    ∃ G : ProdModule Fq Kb, G.n = n ∧ (∀ i, G.φ i = carlitz Fq Kb) ∧ G.cd.ℓ ≤ 1 ∧
      IsNormalized G ∧ HasMaxOrders G

/-- The type of `cor_bm` (`ZilberPinkCurves.Statement`). -/
def CorBmStmt : Prop :=
  ∀ {Ki : Type z} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki] [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki] (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (hPv : H_Pink.{v} Fq)
    (hTv : H_Tate.{v} Fq) (hSiu : H_Siu2 Kb) (hPR : H_PinkRutsche Fq Kb)
    (hBG : H_BosserGalateau Fq Kb) (hBK : H_BinyaminiKato Fq Ki) (hZO : H_ZywinaOpen Fq Kb)
    (hZS : H_ZywinaStruct Fq Kb) (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (n : ℕ)
    (Cv : Set (Fin n → C)) (hC : IsIrred Cv) (hd : varDim Cv = 1)
    (hnv : ∀ a : Fin n → Polynomial Fq, a ≠ 0 → ¬ ∀ x ∈ Cv, carlitzForm (Kb := Kb) a x = 0),
    {x | x ∈ Cv ∧ ∃ a b : Fin n → Polynomial Fq, LinearIndependent (Polynomial Fq) ![a, b] ∧
      carlitzForm (Kb := Kb) a x = 0 ∧ carlitzForm (Kb := Kb) b x = 0}.Finite

end

end ZilberPinkCurves
