module

public import DrinfeldZilberPinkCurves.Proofs.NormalPivot
public import DrinfeldZilberPinkLowDim.Proofs.ZL3

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# The split endomorphism (helper of `lem:normal`)

`pivot_split_aux`: for a relation system `R` with free coordinates `T`, the map
`g(w)_j = g_J(w|_T)_j + [j ∉ T] w_j` is an admissible `A`-linear endomorphism of `G`, the identity
on vectors vanishing on `T`, mapping the `T`-supported vectors onto `H_R`.
-/

universe u v w

namespace ZilberPinkCurves.NormalSplit

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.ParamConstr

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- An additive polynomial with nonzero differential is onto. -/
theorem evalAdd_surjective {b : ℕ → Kb} {B : ℕ} (hB : ∀ l, B < l → b l = 0) (h0 : b 0 ≠ 0)
    (y : Kb) : ∃ x : Kb, evalAdd (Fintype.card Fq) b x = y := by
  classical
  have hq : 2 ≤ Fintype.card Fq := by have := Fintype.one_lt_card (α := Fq); omega
  let p : Polynomial Kb := (∑ i ∈ Finset.range (B + 1),
    Polynomial.C (b i) * Polynomial.X ^ (Fintype.card Fq ^ i)) - Polynomial.C y
  have hcoef : p.coeff 1 = b 0 := by
    simp only [p, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_C]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      have : Fintype.card Fq ^ i ≠ 1 := by
        intro h
        rcases Nat.pow_eq_one.1 h with h | h <;> omega
      simp [Ne.symm this]
    · simp
  have hdeg : p.degree ≠ 0 := by
    intro h
    have h1 : p.natDegree = 0 := Polynomial.natDegree_eq_of_degree_eq_some h
    have : p.coeff 1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    exact h0 (hcoef ▸ this)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root p hdeg
  refine ⟨x, ?_⟩
  rw [endo_eval_sum hB]
  simp only [Polynomial.IsRoot, p, Polynomial.eval_sub, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    sub_eq_zero] at hx
  simpa using hx

local notation "pm" => ZilberPinkLowDim.polyMap

theorem evalAdd_zero' (b : ℕ → Kb) : evalAdd (Fintype.card Fq) b (0 : Kb) = 0 := by
  unfold evalAdd
  refine finsum_eq_zero_of_forall_eq_zero fun e => ?_
  rw [zero_pow (pow_ne_zero _ Fintype.card_ne_zero), mul_zero]

/-- A finite kernel of an `A`-linear endomorphism consists of torsion points. -/
theorem isTorsion_of_finite_ker (G : ProdModule Fq Kb) (g : Fin G.n → MvPolynomial (Fin G.n) Kb)
    (hlin : IsALinear G G Kb g) (hfin : {x | pm g Kb x = 0}.Finite) (x : Fin G.n → Kb)
    (hx : pm g Kb x = 0) : IsTorsion G Kb x := by
  classical
  haveI : Finite {x | pm g Kb x = 0} := hfin.to_subtype
  have h0 : pm g Kb 0 = 0 := ParamProof.map_zero_of_lin hlin
  let f : ℕ → {x | pm g Kb x = 0} := fun i =>
    ⟨G.Phi Kb (Polynomial.X ^ i) x, by
      show pm g Kb _ = 0
      rw [hlin.2, hx, Infra.Phi_zero']⟩
  obtain ⟨i, j, hij, hf⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hf' : G.Phi Kb (Polynomial.X ^ i) x = G.Phi Kb (Polynomial.X ^ j) x := congrArg Subtype.val hf
  have hne : (Polynomial.X ^ j - Polynomial.X ^ i : Polynomial Fq) ≠ 0 := by
    intro h
    have : (Polynomial.X ^ j : Polynomial Fq) = Polynomial.X ^ i := sub_eq_zero.1 h
    have h2 := congrArg Polynomial.natDegree this
    simp at h2
    exact hij h2.symm
  refine ⟨_, hne, funext fun i0 => ?_⟩
  have h3 := congrFun hf' i0
  have h4 : evalAdd (Fintype.card Fq) (phiAG (G.φ i0) (Polynomial.X ^ j))  (x i0) =
      evalAdd (Fintype.card Fq) (phiAG (G.φ i0) (Polynomial.X ^ j - Polynomial.X ^ i)) (x i0) +
      evalAdd (Fintype.card Fq) (phiAG (G.φ i0) (Polynomial.X ^ i)) (x i0) := by
    rw [← Infra.evalAdd_phiAG_add_left, sub_add_cancel]
  have h5 : G.Phi Kb (Polynomial.X ^ j - Polynomial.X ^ i) x i0 =
      evalAdd (Fintype.card Fq) (phiAG (G.φ i0) (Polynomial.X ^ j - Polynomial.X ^ i)) (x i0) := rfl
  rw [Pi.zero_apply, h5]
  have h6 : evalAdd (Fintype.card Fq) (phiAG (G.φ i0) (Polynomial.X ^ i)) (x i0) =
      evalAdd (Fintype.card Fq) (phiAG (G.φ i0) (Polynomial.X ^ j)) (x i0) := h3
  rw [h6] at h4
  linear_combination -h4


/-- **L2.** The split endomorphism. -/
theorem pivot_split_aux (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (G : ProdModule Fq Kb)
    (hG : IsNormalized G) (hmax : HasMaxOrders G) (R : G.RelSys) :
    ∃ (T : Finset (Fin G.n)) (g : Fin G.n → MvPolynomial (Fin G.n) Kb),
      IsALinear G G Kb g ∧ IsAdmissible G G Kb g ∧
        pm g Kb '' {x | ∀ i ∈ (↑T : Set (Fin G.n))ᶜ, x i = 0} = R.specialSet Kb ∧
        ∀ w : Fin G.n → Kb, (∀ i ∈ (↑T : Set (Fin G.n)), w i = 0) → pm g Kb w = w := by
  classical
  obtain ⟨a, B₁, M, Bk, gJ, ha, hMB, ⟨B₂, hBk⟩, hmor, hoff, hdiff, hBkmor, hpiv, hgJev, hgJadd,
      hgJphi, hrange, hfinPhi⟩ :=
    param_construction_ext G hG hmax R (C := Kb)
  have he : Function.Injective (emb R) := emb_injective R
  set e := emb R with he_def
  let T : Finset (Fin G.n) := SpecialGeneric.Jset R
  have hTe : ∀ k, e k ∈ T := fun k => emb_mem R k
  have hTex : ∀ j ∈ T, ∃ k, e k = j := fun j hj => exists_emb R hj
  let g : Fin G.n → MvPolynomial (Fin G.n) Kb := fun j =>
    MvPolynomial.rename e (gJ j) + (if j ∈ T then 0 else MvPolynomial.X j)
  let Qp : (Fin G.n → Kb) → (Fin G.n → Kb) := fun w j => if j ∈ T then 0 else w j
  have hev : ∀ w, pm g Kb w = pm gJ Kb (fun k => w (e k)) + Qp w := by
    intro w; funext j
    by_cases hj : j ∈ T <;>
      simp [ZilberPinkLowDim.polyMap, g, Qp, MvPolynomial.aeval_rename, MvPolynomial.eval_rename, hj, Function.comp_def]
  have hdiag : ∀ (v : Fin R.dim → Kb) k, pm gJ Kb v (e k) =
      evalAdd (Fintype.card Fq) (M (e k) k) (v k) := by
    intro v k
    rw [hgJev, Finset.sum_eq_single k]
    · intro k' _ hk'
      rw [hoff k k' hk']
      simp [evalAdd]
    · simp
  have hQadd : ∀ x y, Qp (x + y) = Qp x + Qp y := by
    intro x y; funext j; simp only [Qp, Pi.add_apply]; split_ifs <;> simp
  have hQphi : ∀ a' w, Qp (G.Phi Kb a' w) = G.Phi Kb a' (Qp w) := by
    intro a' w; funext j
    show (if j ∈ T then 0 else _) = evalAdd _ _ (if j ∈ T then 0 else w j)
    split_ifs
    · exact (Infra.evalAdd_phiAG_zero (G.φ j) Kb a').symm
    · rfl
  have hlin : IsALinear G G Kb g := by
    refine ⟨fun x y => ?_, fun a' x => ?_⟩
    · have h1 : (fun k => (x + y) (e k)) = (fun k => x (e k)) + (fun k => y (e k)) := rfl
      rw [hev, hev, hev, h1, hgJadd, hQadd]; abel
    · have h2 : (fun k => (G.Phi Kb a' x) (e k)) =
          (fun k => evalAdd (Fintype.card Fq) (phiAG (G.φ (e k)) a') (x (e k))) := rfl
      rw [hev, hev, h2, hgJphi, hQphi, Infra.Phi_add']
  have hgJ0 : pm gJ Kb 0 = 0 := by
    have h := hgJadd 0 0
    rw [add_zero] at h
    exact left_eq_add.1 h
  have hQ : ∀ w : Fin G.n → Kb, (∀ i ∈ (↑T : Set (Fin G.n)), w i = 0) → pm g Kb w = w := by
    intro w hw
    rw [hev]
    have h0 : (fun k => w (e k)) = 0 := funext fun k => hw _ (Finset.mem_coe.2 (hTe k))
    rw [h0, hgJ0, zero_add]
    funext j
    simp only [Qp]
    split_ifs with h
    · exact (hw j (Finset.mem_coe.2 h)).symm
    · rfl
  -- extension of a vector on the free coordinates
  obtain ⟨ext, hext_e, hext_n⟩ : ∃ ext : (Fin R.dim → Kb) → (Fin G.n → Kb) → (Fin G.n → Kb),
      (∀ v d k, ext v d (e k) = v k) ∧ (∀ v d j, j ∉ T → ext v d j = d j) := by
    refine ⟨fun v d j => if h : ∃ k, e k = j then v h.choose else d j, fun v d k => ?_,
      fun v d j hj => ?_⟩
    · have h : ∃ k', e k' = e k := ⟨k, rfl⟩
      simp only [h, dite_true]
      rw [he h.choose_spec]
    · have h : ¬ ∃ k, e k = j := fun ⟨k, hk⟩ => hj (hk ▸ hTe k)
      simp only [h, dite_false]
  have hJ : pm g Kb '' {x | ∀ i ∈ (↑T : Set (Fin G.n))ᶜ, x i = 0} = R.specialSet Kb := by
    rw [← hrange]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hQ0 : Qp x = 0 := by
        funext j
        by_cases hj : j ∈ T
        · simp [Qp, hj]
        · simpa [Qp, hj] using hx j (by simpa using hj)
      exact ⟨fun k => x (e k), by rw [hev, hQ0, add_zero]⟩
    · rintro ⟨v, rfl⟩
      refine ⟨ext v 0, fun i hi => ?_, ?_⟩
      · have hi' : i ∉ T := by simpa using hi
        simp [hext_n v 0 i hi']
      · have hv : (fun k => ext v 0 (e k)) = v := funext fun k => hext_e v 0 k
        have hQ0 : Qp (ext v 0) = 0 := by
          funext j
          by_cases hj : j ∈ T
          · simp [Qp, hj]
          · simp [Qp, hj, hext_n v 0 j hj]
        rw [hev, hv, hQ0, add_zero]
  have hsurj : Function.Surjective (pm g Kb) := by
    intro y
    choose u hu using fun k => evalAdd_surjective (Fq := Fq) (b := M (e k) k) (B := B₁)
      (fun l hl => hMB _ _ l hl) (hdiff k) (y (e k))
    refine ⟨ext u (fun j => y j - pm gJ Kb u j), ?_⟩
    have hxe : (fun k => ext u (fun j => y j - pm gJ Kb u j) (e k)) = u :=
      funext fun k => hext_e u (fun j => y j - pm gJ Kb u j) k
    rw [hev, hxe]
    funext j
    simp only [Pi.add_apply, Qp]
    by_cases hj : j ∈ T
    · obtain ⟨k, rfl⟩ := hTex j hj
      rw [hdiag, hu k]; simp [hj]
    · rw [hext_n _ _ j hj]; simp [hj]
  have hfin : {w | pm g Kb w = 0}.Finite := by
    refine (hfinPhi.image (fun v => ext v (fun j => - pm gJ Kb v j))).subset ?_
    intro w hw
    have hw' : pm g Kb w = 0 := hw
    have hQw : ∀ k, Qp w (e k) = 0 := fun k => by simp [Qp, hTe k]
    refine ⟨fun k => w (e k), fun k => ?_, ?_⟩
    · show evalAdd (Fintype.card Fq) (phiAG (G.φ (e k)) a) (w (e k)) = 0
      rw [← hpiv k (w (e k))]
      have h1 : evalAdd (Fintype.card Fq) (M (e k) k) (w (e k)) = 0 := by
        refine (hdiag (fun k => w (e k)) k).symm.trans ?_
        have := congrFun (hev w) (e k)
        rw [hw'] at this
        simpa [hQw k] using this.symm
      rw [h1]
      exact evalAdd_zero' _
    · funext j
      by_cases hj : j ∈ T
      · obtain ⟨k, rfl⟩ := hTex j hj
        show ext (fun k => w (e k)) (fun j => - pm gJ Kb (fun k => w (e k)) j) (e k) = w (e k)
        exact hext_e _ _ k
      · show ext (fun k => w (e k)) (fun j => - pm gJ Kb (fun k => w (e k)) j) j = w j
        rw [hext_n _ _ j hj]
        have := congrFun (hev w) j
        rw [hw'] at this
        simp only [Pi.add_apply, Qp, hj, if_false, Pi.zero_apply] at this
        linear_combination this
  have hadm : IsAdmissible G G Kb g := by
    have hmap := ZilberPinkLowDim.normalized_map_proof hP hT G G hG hG g hlin hsurj
    exact ⟨rfl, hlin.1, hfin, hsurj, fun x hx => isTorsion_of_finite_ker G g hlin hfin x hx,
      hmap.1, hmap.2⟩
  exact ⟨T, g, hlin, hadm, hJ, hQ⟩

end

end ZilberPinkCurves.NormalSplit
