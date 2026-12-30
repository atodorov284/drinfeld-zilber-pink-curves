module

public import DrinfeldZilberPinkCurves.Proofs.Main
public import DrinfeldZilberPinkCurves.Proofs.Omega
public import DrinfeldZilberPinkCurves.Proofs.Carlitz
public import DrinfeldZilberPinkCurves.Proofs.Rigid
public import DrinfeldZilberPinkCurves.Proofs.Limit
public import DrinfeldZilberPinkCurves.Proofs.Indep
public import DrinfeldZilberPinkCurves.Proofs.Commutant
public import DrinfeldZilberPinkCurves.Proofs.CrossBlock
public import DrinfeldZilberPinkCurves.Proofs.CurveHeight
public import DrinfeldZilberPinkCurves.Proofs.Gamma
public import DrinfeldZilberPinkCurves.Proofs.GammaLog
public import DrinfeldZilberPinkCurves.Proofs.NFRel
public import DrinfeldZilberPinkCurves.Proofs.BH
public import DrinfeldZilberPinkCurves.Proofs.Quotient
public import DrinfeldZilberPinkCurves.Proofs.DiffPos
public import DrinfeldZilberPinkCurves.Proofs.Pos
public import DrinfeldZilberPinkCurves.Proofs.OpenMap
public import DrinfeldZilberPinkCurves.Proofs.Moving
public import DrinfeldZilberPinkCurves.Proofs.HasseVar
public import DrinfeldZilberPinkCurves.Proofs.Reduced
public import DrinfeldZilberPinkCurves.Proofs.Pullback
public import DrinfeldZilberPinkCurves.Proofs.Normal
public import DrinfeldZilberPinkCurves.Proofs.BdFin
public import DrinfeldZilberPinkCurves.Proofs.NF
public import DrinfeldZilberPinkCurves.Proofs.Curves
public import DrinfeldZilberPinkCurves.Proofs.BD

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedVariables false

/-!
# Theorem 1.1 and Corollary 1.2

Theorem 1.1 (`main_proof`) and Corollary 1.2 (`cor_bm_proof`, the conjecture of Brownawell and
Masser for powers of the Carlitz module), assembled from the results of `Proofs/*.lean`. Section 1
instantiates the intermediate results, Sections 2 and 3 give the main theorems from the
finiteness theorem for curves and from the bounded degree theorem, and Section 4 proves them.
`DrinfeldZilberPinkCurves/Main.lean` restates both with the statements of the paper.
-/

universe u v w z

namespace ZilberPinkCurves.HeadlineFinal

open DenisAxSchanuel WeakZilberPink ZilberPink ZilberPinkLowDim

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-! ## 1. Frozen statements proved outright -/

theorem indep_proof : IndepStmt Fq Kb :=
  Indep.indep_of_deps Commutant.commutant_proof (CrossBlock.crossblock_proof Fq Kb)

theorem limit_proof : LimitStmt Fq Kb :=
  Limit.limit_of_deps (Gamma.gammanorm_proof Fq Kb) CurveHeight.curveheight_proof indep_proof

theorem diffpos_proof : DiffposStmt.{v, w, z} Fq Kb :=
  ZilberPinkCurves.diffpos_of_deps Pos.pos_proof

theorem rigid_pairs_proof : RigidPairsStmt.{v, w, z} Fq Kb :=
  Rigid.rigid_pairs_of_deps diffpos_proof CurveHeight.curveheight_proof NFRel.nfrel_proof

theorem bh_finite_proof : BhFiniteStmt.{v, w, z} Fq Kb :=
  BH.bh_finite_of_deps (Gamma.gammanorm_proof Fq Kb) (GammaLog.logalg_proof Fq Kb)
    NFRel.nfrel_proof

theorem quotient_proof : QuotientStmt.{v, w, z} Fq Kb :=
  Quotient.quotient_of_deps NFRel.nfrel_proof

theorem moving_proof : MovingStmt Fq Kb :=
  Moving.moving_of_deps (HasseVar.hassevar_proof Fq Kb)

theorem reduced_cor_proof : ReducedCorStmt Fq Kb :=
  Reduced.reduced_cor_proof Fq Kb

theorem bdfin_proof : BdfinStmt Fq Kb :=
  BdFin.bdfin_of_deps reduced_cor_proof moving_proof

/-! ## 2. The headline from `thm:curves` -/

/-- **`thm:main`** modulo `thm:curves` (the only remaining internal input). -/
theorem main_of_curves (hcur : CurvesFiniteStmt.{v, w, z} Fq Kb) : MainStmt.{u, v, w, z} Fq Kb :=
  Main.main_of_deps (Omega.omega_finite_of_deps hcur)

/-- **`cor:bm`** modulo `thm:curves`. No cross-isogeny hypothesis. -/
theorem cor_bm_of_curves (hcur : CurvesFiniteStmt.{v, w, z} Fq Kb) :
    CorBmStmt.{u, v, w, z} Fq Kb :=
  Main.cor_bm_of_deps (main_of_curves hcur) Carlitz.carlitz_power_proof

/-! ## 3. The headline from `thm:bd` -/

/-- **`thm:curves`** modulo `thm:bd`. -/
theorem curves_finite_of_bd (hbd : BdStmt.{v, w, z} Fq Kb) : CurvesFiniteStmt.{v, w, z} Fq Kb :=
  Curves.curves_finite_of_deps (NF.nf_finite_of_deps NFRel.nfrel_proof hbd bdfin_proof)
    Pullback.maximal_admissible_ncls_proof Pullback.pullback_proof Normal.normal_form_exists_proof

/-- **`thm:main`** modulo `thm:bd` (the only remaining internal input). -/
theorem main_of_bd (hbd : BdStmt.{v, w, z} Fq Kb) : MainStmt.{u, v, w, z} Fq Kb :=
  main_of_curves (curves_finite_of_bd hbd)

/-- **`cor:bm`** modulo `thm:bd`. No cross-isogeny hypothesis. -/
theorem cor_bm_of_bd (hbd : BdStmt.{v, w, z} Fq Kb) : CorBmStmt.{u, v, w, z} Fq Kb :=
  cor_bm_of_curves (curves_finite_of_bd hbd)

/-! ## 4. The headline -/

/-- **`thm:bd`**, wired from `bh_finite`, `nfrel`, `limit`, `quotient`, `rigid_pairs`. -/
theorem bd_proof : BdStmt.{v, w, z} Fq Kb :=
  BD.bd_of_deps bh_finite_proof NFRel.nfrel_proof limit_proof quotient_proof rigid_pairs_proof

/-- **`thm:curves`.** -/
theorem curves_finite_proof : CurvesFiniteStmt.{v, w, z} Fq Kb := curves_finite_of_bd bd_proof

/-- **`thm:main` (Theorem 1.1)**, with exactly the frozen type of `main`: only the paper's external
hypotheses (binders of `main`) remain. -/
theorem main_proof : MainStmt.{u, v, w, z} Fq Kb := main_of_bd bd_proof

/-- **`cor:bm` (Corollary 1.2, Brownawell-Masser)**, with exactly the frozen type of `cor_bm`. No
cross-isogeny hypothesis (`CrossHyp`, `H_ZywinaNorm`, `H_ZywinaTateInfKt`). -/
theorem cor_bm_proof : CorBmStmt.{u, v, w, z} Fq Kb := cor_bm_of_bd bd_proof

end

end ZilberPinkCurves.HeadlineFinal
