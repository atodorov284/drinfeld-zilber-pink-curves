module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkCurves.Infra.Stmts
public import DrinfeldZilberPinkLowDim.Proofs.Sec9Row

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# `lem:homkt` (release manuscript, Lemma 6.4)

`homkt_proof : HomktStmt Fq Kb`: a `k̄(t)`-linear `τ_0`-equivariant map `M_i(t) → M_j(t)` between
the `t`-motives of modules in different blocks vanishes. In matrix form (`tauMat`): if
`σ(g) F_0 T_i = g T_j σ(F_0)` with `g ≠ 0`, then `F_0 = 0`.

Route (simpler than the lattice/determinant argument of the paper, see `MANUSCRIPT_ISSUES.md`):

* **Part A (`exists_poly_intertwiner`).** The ideal `I = {d | g ∣ d F_0}` of denominators of
  `F = F_0/g` is principal, `I = (g_0)` with `g_0` monic. With the explicit "adjugates" `S_l`
  (`tauAdj`, `S_l T_l = T_l S_l = (t - θ)`), the equation gives `σ(g_0) ∣ (t - θ) g_0` and
  `g_0 ∣ (t - θ) σ(g_0)`, hence `σ(g_0) = g_0` (both are monic of the same degree). Then
  `H = g_0 F` is a polynomial matrix with `H T_i = T_j σ(H)`, and `H ≠ 0`.
* **Part B (`eq_zero_of_intertwiner`).** The coordinate map `κ : k̄[t]^{n'} → 𝒦{τ_0}`,
  `(h_k) ↦ ∑_k ∑_m h_{k,m} τ_0^k Φ_j^m`, satisfies `κ(T_j σ(v)) = τ_0 κ(v)` and is injective
  (Horner form, `Φ_j` has degree `n'`). For `u = κ(H e_0)`, the columns give `κ(H e_k) = τ_0^k u`
  and the last column gives `u Φ_j = Φ_i u`. By `Sec9Row.descend` `u` comes from a morphism
  `ψ_j → ψ_i` of Drinfeld modules (this contains the `𝔽_q`-linearity step), which is `0` by
  `ClassData.sep`. So `u = 0`, hence `H e_0 = 0` and all columns of `H` vanish.

Author: `steinitz-opus` (2026-12-30).
-/

namespace ZilberPinkCurves.HomKt

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
open ZilberPinkLowDim.Sec9Draft ZilberPinkLowDim.SkewPolyRow ZilberPinkLowDim.SkewLaurent
open Polynomial

noncomputable section

/-! ## Part A: clearing denominators by a Frobenius-fixed polynomial -/

section PartA

variable {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Two monic polynomials of the same degree with `s ∣ (t - θ) g` and `g ∣ (t - θ) s` are equal. -/
theorem monic_eq_of_dvd_X_sub_C {s g : K[X]} (θ : K) (hs : s.Monic) (hg : g.Monic)
    (hdeg : s.natDegree = g.natDegree) (h1 : s ∣ (X - C θ) * g) (h2 : g ∣ (X - C θ) * s) :
    s = g := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  have hs0 : s ≠ 0 := hs.ne_zero
  have hg0 : g ≠ 0 := hg.ne_zero
  have hab : (X - C θ) * (X - C θ) = a * b := by
    have : (s * g) * ((X - C θ) * (X - C θ)) = (s * g) * (a * b) := by
      calc (s * g) * ((X - C θ) * (X - C θ)) = ((X - C θ) * g) * ((X - C θ) * s) := by ring
        _ = (s * a) * (g * b) := by rw [ha, hb]
        _ = (s * g) * (a * b) := by ring
    exact mul_left_cancel₀ (mul_ne_zero hs0 hg0) this
  have hp := Polynomial.prime_X_sub_C θ
  rcases hp.dvd_or_dvd (show X - C θ ∣ a * b from ⟨X - C θ, by rw [← hab]⟩) with ⟨a', rfl⟩ | ⟨b', rfl⟩
  · have : g = s * a' := by
      have hX : X - C θ ≠ 0 := X_sub_C_ne_zero θ
      apply mul_left_cancel₀ hX
      rw [ha]; ring
    exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hs hg ⟨a', this⟩ hdeg.ge).symm
  · have : s = g * b' := by
      have hX : X - C θ ≠ 0 := X_sub_C_ne_zero θ
      apply mul_left_cancel₀ hX
      rw [hb]; ring
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hg hs ⟨b', this⟩ hdeg.le

theorem map_smul_matrix (f : K[X] →+* K[X]) (c : K[X]) (M : Matrix n n K[X]) :
    (c • M).map f = f c • M.map f := by
  ext a b; simp [map_mul]

/-- **Part A.** If `σ(g) F_0 T_i = g T_j σ(F_0)` with `g ≠ 0`, `F_0 ≠ 0`, and `S_j T_j = (t-θ)`,
`T_i S_i = (t-θ)`, then some nonzero polynomial matrix `H` (namely `g_0 F_0 / g`, `g_0` the monic
generator of the ideal of denominators) satisfies `H T_i = T_j σ(H)`. -/
theorem exists_poly_intertwiner (θ : K) (Ti Tj Si Sj : Matrix n n K[X])
    (hSj : Sj * Tj = (X - C θ) • (1 : Matrix n n K[X]))
    (hSi : Ti * Si = (X - C θ) • (1 : Matrix n n K[X]))
    (F₀ : Matrix n n K[X]) (hF : F₀ ≠ 0) (g : K[X]) (hg : g ≠ 0)
    (heq : Polynomial.map (frobenius K p) g • (F₀ * Ti) =
      g • (Tj * F₀.map (Polynomial.map (frobenius K p)))) :
    ∃ H : Matrix n n K[X], H ≠ 0 ∧ H * Ti = Tj * H.map (Polynomial.map (frobenius K p)) := by
  classical
  set σ : K[X] →+* K[X] := Polynomial.mapRingHom (frobenius K p) with hσdef
  set σ' : K[X] →+* K[X] := Polynomial.mapRingHom ((frobeniusEquiv K p).symm : K →+* K)
  have hσσ' : ∀ x, σ (σ' x) = x := fun x => by
    simp only [σ, σ', coe_mapRingHom, Polynomial.map_map]
    conv_rhs => rw [← Polynomial.map_id (p := x)]
    congr 1; ext c; simp
  have hσ'σ : ∀ x, σ' (σ x) = x := fun x => by
    simp only [σ, σ', coe_mapRingHom, Polynomial.map_map]
    conv_rhs => rw [← Polynomial.map_id (p := x)]
    congr 1; ext c; simp
  have hσinj : Function.Injective σ := Function.LeftInverse.injective hσ'σ
  change σ g • (F₀ * Ti) = g • (Tj * F₀.map σ) at heq
  change ∃ H : Matrix n n K[X], H ≠ 0 ∧ H * Ti = Tj * H.map σ
  have hσg : σ g ≠ 0 := fun h => hg (hσinj (by rw [h, map_zero]))
  -- the ideal of denominators
  let I : Ideal K[X] :=
    { carrier := {d | ∀ a b, g ∣ d * F₀ a b}
      add_mem' := fun {x y} hx hy a b => by rw [add_mul]; exact dvd_add (hx a b) (hy a b)
      zero_mem' := fun a b => by simp
      smul_mem' := fun c x hx a b => by
        rw [smul_eq_mul, mul_assoc]; exact dvd_mul_of_dvd_right (hx a b) c }
  have hgI : g ∈ I := fun a b => dvd_mul_right g _
  set gen := Submodule.IsPrincipal.generator I
  have hspan : I = Ideal.span {gen} := (Ideal.span_singleton_generator I).symm
  have hgen0 : gen ≠ 0 := by
    intro h; rw [h, Ideal.span_singleton_eq_bot.2 rfl] at hspan
    exact hg (by rw [hspan] at hgI; exact hgI)
  set g0 := gen * C (leadingCoeff gen)⁻¹
  have hg0m : g0.Monic := monic_mul_leadingCoeff_inv hgen0
  have hmem : ∀ d, d ∈ I ↔ g0 ∣ d := fun d => by
    rw [hspan, Ideal.mem_span_singleton]
    constructor
    · intro h; exact dvd_trans ⟨C (leadingCoeff gen), by
        rw [mul_assoc, ← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.2 hgen0), C_1, mul_one]⟩ h
    · intro h; exact dvd_trans (dvd_mul_right gen _) h
  have hg0I : g0 ∈ I := (hmem g0).2 dvd_rfl
  choose Q hQ using fun a b => hg0I a b
  have hQ' : g0 • F₀ = g • Matrix.of Q := by ext a b; simp [hQ a b]
  -- Claim A
  have hA : σ g0 ∣ (X - C θ) * g0 := by
    have key : (g * ((X - C θ) * g0)) • F₀.map σ = (g * σ g) • (Sj * Matrix.of Q * Ti) := by
      have e1 := congrArg (fun M => g0 • (Sj * M)) heq
      simp only [Matrix.mul_smul, ← Matrix.mul_assoc, hSj, Matrix.smul_mul, Matrix.one_mul,
        smul_smul] at e1
      have e2 : g0 • (Sj * F₀ * Ti) = g • (Sj * Matrix.of Q * Ti) := by
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, hQ', Matrix.mul_smul, Matrix.smul_mul]
      rw [show g0 * σ g = σ g * g0 by ring, ← smul_smul, e2, smul_smul] at e1
      rw [show g * ((X - C θ) * g0) = g0 * (g * (X - C θ)) by ring, ← e1, mul_comm]
    have key' : ((X - C θ) * g0) • F₀.map σ = σ g • (Sj * Matrix.of Q * Ti) := by
      apply smul_right_injective (Matrix n n K[X]) hg
      simp only [smul_smul]; exact key
    have hdiv : ∀ a b, σ g ∣ ((X - C θ) * g0) * σ (F₀ a b) := fun a b => by
      have := congrFun (congrFun key' a) b
      simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at this
      rw [this]; exact dvd_mul_right _ _
    have hI : σ' ((X - C θ) * g0) ∈ I := fun a b => by
      have := map_dvd σ' (hdiv a b)
      simp only [map_mul, hσ'σ] at this ⊢; exact this
    have := map_dvd σ ((hmem _).1 hI)
    rwa [hσσ'] at this
  -- Claim B
  have hQσ : σ g0 • F₀.map σ = σ g • (Matrix.of Q).map σ := by
    rw [← map_smul_matrix, ← map_smul_matrix, hQ']
  have hB : g0 ∣ (X - C θ) * σ g0 := by
    have e1 := congrArg (fun M => σ g0 • (M * Si)) heq
    simp only [Matrix.smul_mul, Matrix.mul_assoc, hSi, Matrix.mul_smul, Matrix.mul_one,
      smul_smul] at e1
    have e2 : σ g0 • (Tj * (F₀.map σ * Si)) = σ g • (Tj * ((Matrix.of Q).map σ * Si)) := by
      rw [← Matrix.mul_smul, ← Matrix.smul_mul, hQσ, Matrix.smul_mul, Matrix.mul_smul]
    rw [show σ g0 * g = g * σ g0 by ring, ← smul_smul g, e2, smul_smul] at e1
    have key : ((X - C θ) * σ g0) • F₀ = g • (Tj * ((Matrix.of Q).map σ * Si)) := by
      apply smul_right_injective (Matrix n n K[X]) hσg
      simp only [smul_smul]
      rw [show σ g * ((X - C θ) * σ g0) = σ g0 * (σ g * (X - C θ)) by ring, e1, mul_comm]
    refine (hmem _).1 fun a b => ?_
    have := congrFun (congrFun key a) b
    simp only [Matrix.smul_apply, smul_eq_mul] at this
    rw [this]; exact dvd_mul_right _ _
  have hfix : σ g0 = g0 :=
    monic_eq_of_dvd_X_sub_C θ (hg0m.map _) hg0m (natDegree_map _) hA hB
  refine ⟨Matrix.of Q, fun h0 => hF ?_, ?_⟩
  · have : g0 • F₀ = 0 := by rw [hQ', h0, smul_zero]
    exact (smul_eq_zero.1 this).resolve_left hg0m.ne_zero
  · apply smul_right_injective (Matrix n n K[X]) (mul_ne_zero hg hσg)
    simp only
    calc (g * σ g) • (Matrix.of Q * Ti) = σ g • ((g • Matrix.of Q) * Ti) := by
          rw [Matrix.smul_mul, smul_smul, mul_comm]
      _ = σ g • ((g0 • F₀) * Ti) := by rw [hQ']
      _ = g0 • (σ g • (F₀ * Ti)) := by rw [Matrix.smul_mul, smul_smul, smul_smul, mul_comm]
      _ = g0 • (g • (Tj * F₀.map σ)) := by rw [heq]
      _ = g • (Tj * (σ g0 • F₀.map σ)) := by
          rw [hfix, Matrix.mul_smul, smul_smul, smul_smul, mul_comm]
      _ = g • (Tj * (σ g • (Matrix.of Q).map σ)) := by rw [hQσ]
      _ = (g * σ g) • (Tj * (Matrix.of Q).map σ) := by rw [Matrix.mul_smul, smul_smul]

end PartA

/-! ## The explicit adjugate of `tauMat` -/

section TauAdj

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type*} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (w : ℕ)

/-- `S e_0 = ∑_{0 < a ≤ n'} b_a e_{a-1}` and `S e_c = (t - θ) e_{c-1}` for `c ≥ 1`. -/
def tauAdj (ψ : DrinfeldData Fq Kb) (n' : ℕ) : Matrix (Fin n') (Fin n') (Polynomial Kb) :=
  fun d c =>
    if c.val = 0 then Polynomial.C (tau0Coeff w ψ (d.val + 1))
    else if d.val + 1 = c.val then Polynomial.X - Polynomial.C (DenisAxSchanuel.theta Fq Kb)
    else 0

theorem tauAdj_mul (ψ : DrinfeldData Fq Kb) (n' : ℕ) (hn : tau0Coeff w ψ n' ≠ 0) (hn0 : 0 < n') :
    tauAdj w ψ n' * tauMat w ψ n' =
      (X - C (DenisAxSchanuel.theta Fq Kb)) • (1 : Matrix (Fin n') (Fin n') Kb[X]) := by
  refine Matrix.ext fun a c => ?_
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, tauAdj, tauMat]
  by_cases hc : c.val + 1 < n'
  · simp only [hc, ite_true]
    rw [Finset.sum_eq_single ⟨c.val+1, hc⟩]
    · simp only [Fin.ext_iff]
      split_ifs <;> simp_all <;> omega
    · intro d _ hd
      have : d.val ≠ c.val + 1 := fun h => hd (Fin.ext h)
      simp [this]
    · simp
  · simp only [hc, ite_false]
    have hc' : c.val = n' - 1 := by omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hn0⟩)]
    simp only [Fin.val_mk, ite_true]
    by_cases ha : a.val + 1 < n'
    · rw [Finset.sum_eq_single ⟨a.val + 1, ha⟩]
      · have hac : a ≠ c := fun h => by subst h; omega
        simp only [Fin.val_mk, show a.val + 1 ≠ 0 by omega, ite_false, ite_true, hac]
        rw [smul_zero]; ring
      · intro d hd hd'
        have hd0 : d.val ≠ 0 := fun h => (Finset.mem_erase.1 hd).1 (Fin.ext h)
        have : a.val + 1 ≠ d.val := fun h => hd' (Fin.ext h.symm)
        simp [hd0, this]
      · intro h
        exact absurd (Finset.mem_erase.2 ⟨fun h' => by simp [Fin.ext_iff] at h', Finset.mem_univ _⟩) h
    · rw [Finset.sum_eq_zero]
      · have hac : a = c := Fin.ext (by omega)
        have ha' : a.val + 1 = n' := by omega
        simp only [hac, ite_true, add_zero, mul_one]
        rw [show c.val + 1 = n' by omega, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hn, C_1, one_mul, smul_eq_mul, mul_one]
      · intro d hd
        have hd0 : d.val ≠ 0 := fun h => (Finset.mem_erase.1 hd).1 (Fin.ext h)
        have : a.val + 1 ≠ d.val := by omega
        simp [hd0, this]

theorem tauMat_mul_tauAdj (ψ : DrinfeldData Fq Kb) (n' : ℕ) (hn : tau0Coeff w ψ n' ≠ 0)
    (hn0 : 0 < n') :
    tauMat w ψ n' * tauAdj w ψ n' =
      (X - C (DenisAxSchanuel.theta Fq Kb)) • (1 : Matrix (Fin n') (Fin n') Kb[X]) := by
  refine Matrix.ext fun a c => ?_
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, tauAdj, tauMat, smul_eq_mul]
  by_cases hc : c.val = 0
  · simp only [hc, ite_true]
    have h1 : C (tau0Coeff w ψ n')⁻¹ * C (tau0Coeff w ψ n') = 1 := by
      rw [← C_mul, inv_mul_cancel₀ hn, C_1]
    have hl : n' - 1 < n' := by omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨n' - 1, hl⟩)]
    simp only [show n' - 1 + 1 = n' by omega, lt_irrefl, ite_false]
    by_cases ha : a.val = 0
    · rw [Finset.sum_eq_zero]
      · have hac : a = c := Fin.ext (by omega)
        simp only [ite_true, hac, add_zero, mul_one]
        rw [if_pos hc]
        linear_combination (X - C (DenisAxSchanuel.theta Fq Kb)) * h1
      · intro d hd
        have hd1 : d.val + 1 < n' := by
          have := (Finset.mem_erase.1 hd).1
          have : d.val ≠ n' - 1 := fun h => this (Fin.ext h)
          omega
        rw [if_pos hd1, if_neg (by omega), zero_mul]
    · have hap : a.val - 1 < n' := by omega
      rw [Finset.sum_eq_single ⟨a.val - 1, hap⟩]
      · have hac : a ≠ c := fun h => ha (by rw [h]; exact hc)
        rw [if_pos (show a.val - 1 + 1 < n' by omega), if_pos (show a.val = a.val - 1 + 1 by omega),
          if_neg ha, if_neg hac, show a.val - 1 + 1 = a.val by omega]
        linear_combination (-C (tau0Coeff w ψ a.val)) * h1
      · intro d hd hd'
        have hd1 : d.val + 1 < n' := by
          have := (Finset.mem_erase.1 hd).1
          have : d.val ≠ n' - 1 := fun h => this (Fin.ext h)
          omega
        have : a.val ≠ d.val + 1 := fun h => hd' (Fin.ext (by simp; omega))
        simp [hd1, this]
      · intro h
        refine absurd (Finset.mem_erase.2 ⟨fun h' => ?_, Finset.mem_univ _⟩) h
        simp [Fin.ext_iff] at h'
        omega
  · simp only [hc, ite_false]
    have hcp : c.val - 1 < n' := by omega
    rw [Finset.sum_eq_single ⟨c.val - 1, hcp⟩]
    · simp only [Fin.val_mk, show c.val - 1 + 1 = c.val by omega, ite_true,
        show c.val - 1 + 1 < n' by omega, Fin.ext_iff]
      split_ifs <;> simp_all
    · intro d _ hd
      have : d.val + 1 ≠ c.val := fun h => hd (Fin.ext (by simp; omega))
      simp [this]
    · simp

end TauAdj

/-! ## Generic skew Laurent facts -/

section SkewGeneric

variable {K : Type*} [Field K] {s : RingAut K}

theorem single_zero' (n : ℤ) : single (s := s) n (0 : K) = 0 := by
  ext k; simp [coeff_single]

theorem single_add' (n : ℤ) (a b : K) :
    single (s := s) n (a + b) = single n a + single n b := by
  ext k; simp only [coeff_single, SkewLaurent.coeff_add, Pi.add_apply]; split_ifs <;> simp

theorem single_zero_mul_single (n : ℤ) (a b : K) :
    (single 0 a * single n b : SkewLaurent s) = single n (a * b) := by
  rw [single_mul_single]; simp

/-- **Horner uniqueness.** If `Φ` has degree exactly `n' ≥ 1` and the `Q_m` have degree `< n'`,
then `∑_{m < N} Q_m Φ^m = 0` forces every `Q_m = 0`. -/
theorem horner_zero {Φ : SkewLaurent s} {n' : ℕ} (hn : 0 < n') (hΦ : PolyB Φ n')
    (htop : Φ.coeff n' ≠ 0) :
    ∀ (N : ℕ) (Q : ℕ → SkewLaurent s), (∀ m, PolyB (Q m) (n' - 1)) →
      ∑ m ∈ Finset.range N, Q m * Φ ^ m = 0 → ∀ m < N, Q m = 0 := by
  intro N
  induction N with
  | zero => intro Q _ _ m hm; omega
  | succ N ih =>
    intro Q hQ hsum
    rw [Finset.sum_range_succ'] at hsum
    set A := ∑ m ∈ Finset.range N, Q (m + 1) * Φ ^ m with hA
    have hsplit : A * Φ + Q 0 = 0 := by
      rw [hA, Finset.sum_mul]
      simpa only [pow_succ, mul_assoc, pow_zero, mul_one] using hsum
    have hApoly : A.IsPoly := by
      rw [hA]
      induction N with
      | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact fun _ _ => rfl
      | succ N' _ =>
        refine Finset.sum_induction _ (fun f : SkewLaurent s => f.IsPoly)
          (fun f g hf hg => isPoly_add hf hg) (fun _ _ => rfl) fun m _ => ?_
        exact isPoly_mul (hQ _).isPoly (isPoly_pow hΦ.isPoly m)
    have hA0 : A = 0 := by
      by_contra hne
      obtain ⟨d, hd, hdc⟩ := exists_top hApoly hne
      have h1 := coeff_mul_top hd hΦ
      have h2 : (A * Φ).coeff ((d + n' : ℕ) : ℤ) = 0 := by
        have : A * Φ = -Q 0 := eq_neg_of_add_eq_zero_left hsplit
        rw [this, SkewLaurent.coeff_neg, Pi.neg_apply, hQ 0 _ (Or.inr (by push_cast; omega)), neg_zero]
      rw [h2] at h1
      exact (mul_ne_zero hdc ((_root_.map_ne_zero _).2 htop)) h1.symm
    have hQ0 : Q 0 = 0 := by rw [hA0, zero_mul, zero_add] at hsplit; exact hsplit
    intro m hm
    rcases m with _ | m
    · exact hQ0
    · exact ih (fun m => Q (m + 1)) (fun m => hQ _) (by rw [← hA, hA0]) m (by omega)

end SkewGeneric

theorem tau0Coeff_top (Fq : Type*) [Field Fq] [Fintype Fq] (Kb : Type*) [Field Kb]
    [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    {w : ℕ} (hw : 0 < w) (ψ : DrinfeldData Fq Kb) :
    tau0Coeff w ψ (w * ψ.r) ≠ 0 := by
  rw [tau0Coeff, if_pos (Dvd.intro _ rfl), Nat.mul_div_cancel_left _ hw]
  exact phiCoeffsG_top ψ

/-! ## The coordinate map `κ : k̄[t]^{n'} → 𝒦{τ_0}` -/

section Coord

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type*} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (p : ℕ) [Fact p.Prime] [CharP Kb p] (w : ℕ) (U : Ultrafilter ℕ)

local notation "ι" => algebraMap Kb (Kst (Kb := Kb) U)

/-- `s(t) e_k ↦ ∑_m s_m τ_0^k Φ^m`. -/
def k1 (Φ : LL p U (Kb := Kb)) (k : ℕ) (s : Kb[X]) : LL p U (Kb := Kb) :=
  s.sum fun m a => single (k : ℤ) (ι a) * Φ ^ m

variable {p U}

theorem k1_add (Φ : LL p U (Kb := Kb)) (k : ℕ) (s t : Kb[X]) :
    k1 p U Φ k (s + t) = k1 p U Φ k s + k1 p U Φ k t :=
  Polynomial.sum_add_index _ _ _ (fun i => by simp [single_zero'])
    (fun i a b => by rw [map_add, single_add', add_mul])

/-- `k1` as an additive map. -/
def k1h (Φ : LL p U (Kb := Kb)) (k : ℕ) : Kb[X] →+ LL p U (Kb := Kb) :=
  AddMonoidHom.mk' (k1 p U Φ k) (k1_add Φ k)

theorem k1h_apply (Φ : LL p U (Kb := Kb)) (k : ℕ) (s : Kb[X]) : k1h Φ k s = k1 p U Φ k s := rfl

theorem k1_monomial (Φ : LL p U (Kb := Kb)) (k m : ℕ) (a : Kb) :
    k1 p U Φ k (monomial m a) = single (k : ℤ) (ι a) * Φ ^ m :=
  Polynomial.sum_monomial_index _ _ (by simp [single_zero'])

theorem k1_C_mul (Φ : LL p U (Kb := Kb)) (k : ℕ) (c : Kb) (s : Kb[X]) :
    k1 p U Φ k (C c * s) = single 0 (ι c) * k1 p U Φ k s := by
  induction s using Polynomial.induction_on' with
  | add f g hf hg => rw [mul_add, k1_add, k1_add, hf, hg, mul_add]
  | monomial m a =>
    rw [C_mul_monomial, k1_monomial, k1_monomial, ← mul_assoc, single_zero_mul_single, map_mul]

theorem k1_X_mul (Φ : LL p U (Kb := Kb)) (k : ℕ) (s : Kb[X]) :
    k1 p U Φ k (X * s) = k1 p U Φ k s * Φ := by
  induction s using Polynomial.induction_on' with
  | add f g hf hg => rw [mul_add, k1_add, k1_add, hf, hg, add_mul]
  | monomial m a => rw [X_mul_monomial, k1_monomial, k1_monomial, pow_succ, mul_assoc]

theorem k1_frob (Φ : LL p U (Kb := Kb)) (k : ℕ) (s : Kb[X]) :
    single 1 1 * k1 p U Φ k s = k1 p U Φ (k + 1) (s.map (frobenius Kb p)) := by
  induction s using Polynomial.induction_on' with
  | add f g hf hg => rw [Polynomial.map_add, k1_add, k1_add, mul_add, hf, hg]
  | monomial m a =>
    rw [Polynomial.map_monomial, k1_monomial, k1_monomial, ← mul_assoc, single_mul_single, one_mul,
      show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, Sec9Row.sK_pow_iota, pow_one, frobenius_def]
    congr 2; push_cast; ring

theorem single_one_pow (k : ℕ) : (single 1 1 : LL p U (Kb := Kb)) ^ k = single (k : ℤ) 1 := by
  induction k with
  | zero => ext j; simp [coeff_single, SkewLaurent.coeff_one]
  | succ k ih => rw [pow_succ, ih, single_mul_single, map_one, mul_one]; push_cast; rfl

theorem coeff_finset_sum {ι' : Type*} (t : Finset ι') (f : ι' → LL p U (Kb := Kb)) (k : ℤ) :
    (∑ i ∈ t, f i).coeff k = ∑ i ∈ t, (f i).coeff k := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, SkewLaurent.coeff_add,
      Pi.add_apply, ih]

omit [IsAlgClosed Kb] in
theorem tau0Coeff_zero (ψ : DrinfeldData Fq Kb) : tau0Coeff w ψ 0 = DenisAxSchanuel.theta Fq Kb := by
  simp [tau0Coeff, DrinfeldData.phiCoeffsG]

/-- `Φ = ∑_{a ≤ n'} b_a τ_0^a`, `b_a = tau0Coeff`. -/
theorem Phi_expand (hw : 0 < w) (ψ : DrinfeldData Fq Kb) :
    Sec9Row.Phi p w U ψ = ∑ a ∈ Finset.range (w * ψ.r + 1),
      single (a : ℤ) (ι (tau0Coeff w ψ a)) := by
  ext k
  rw [coeff_finset_sum, Sec9Row.Phi, Sec9Row.coeff_Emb p w U hw _ _ (Sec9Row.phiX_supp ψ),
    Sec9Row.phiAG_X_eq]
  simp only [coeff_single]
  rcases lt_or_ge k 0 with hk | hk
  · rw [if_neg (by omega), Finset.sum_eq_zero]
    intro a _; rw [if_neg (by omega)]
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  have hdvd : ((w : ℤ) ∣ (j : ℤ)) ↔ w ∣ j := Int.natCast_dvd_natCast
  rcases le_or_gt j (w * ψ.r) with hj | hj
  · rw [Finset.sum_eq_single j]
    · simp only [ite_true, tau0Coeff]
      by_cases hwj : w ∣ j
      · rw [if_pos ⟨hk, hdvd.2 hwj⟩, if_pos hwj]
        congr 2
      · rw [if_neg (fun h => hwj (hdvd.1 h.2)), if_neg hwj, map_zero]
    · intro a _ ha; rw [if_neg (by exact_mod_cast Ne.symm ha)]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · rw [Finset.sum_eq_zero (fun a ha => by
      rw [if_neg (by have := Finset.mem_range.1 ha; omega)])]
    split_ifs with h
    · obtain ⟨i, hi⟩ := hdvd.1 h.2
      rw [hi, show ((w * i : ℕ) : ℤ) / w = (i : ℤ) by push_cast; exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hw.ne'), Int.toNat_natCast,
        phiCoeffsG_support ψ i (by rw [hi] at hj; exact (Nat.mul_lt_mul_left hw).1 hj), map_zero]
    · rfl

/-- The last column of `T`: `∑_a κ_a(β((t·[a=0]) - b_a) s) = κ_{n'}(s)` when
`Φ = ∑_{a ≤ n'} b_a τ_0^a` and `β = b_{n'}^{-1}`. -/
theorem last_col (Φ : LL p U (Kb := Kb)) (b : ℕ → Kb) (n' : ℕ) (hn0 : 0 < n') (hb : b n' ≠ 0)
    (hΦ : Φ = ∑ a ∈ Finset.range (n' + 1), single (a : ℤ) (ι (b a))) (s : Kb[X]) :
    ∑ a ∈ Finset.range n', k1 p U Φ a (C (b n')⁻¹ * ((if a = 0 then X else 0) - C (b a)) * s) =
      k1 p U Φ n' s := by
  induction s using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [mul_add, k1_add, Finset.sum_add_distrib, hf, hg]
  | monomial m e =>
    have hterm : ∀ a : ℕ, k1 p U Φ a (C (b n')⁻¹ * ((if a = 0 then X else 0) - C (b a)) *
        monomial m e) = single 0 (ι (b n')⁻¹) * ((if a = 0 then single 0 (ι e) * Φ * Φ ^ m else 0) -
          single (a : ℤ) (ι (b a * e)) * Φ ^ m) := by
      intro a
      rw [mul_assoc, k1_C_mul, sub_mul, ← k1h_apply, map_sub, k1h_apply, k1h_apply, k1_C_mul,
        k1_monomial, ← mul_assoc, single_zero_mul_single, ← map_mul]
      congr 2
      split_ifs with ha
      · subst ha; rw [k1_X_mul, k1_monomial, mul_assoc, mul_assoc, ← pow_succ', ← pow_succ]; rfl
      · rw [zero_mul, ← k1h_apply, map_zero]
    rw [Finset.sum_congr rfl fun a _ => hterm a, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_ite_eq' (Finset.range n') 0, if_pos (Finset.mem_range.2 hn0), k1_monomial]
    conv_lhs => rw [hΦ, Finset.mul_sum, Finset.sum_range_succ, add_mul, ← Finset.sum_mul]
    simp only [single_zero_mul_single, ← map_mul, ← Finset.sum_mul]
    rw [Finset.sum_congr rfl fun a _ => by rw [mul_comm e (b a)], add_sub_cancel_left, ← mul_assoc,
      single_zero_mul_single, ← map_mul, ← mul_assoc, mul_comm _ e, mul_assoc,
      inv_mul_cancel₀ hb, mul_one, ← hΦ]

/-- `κ(v) = ∑_k κ_k(v_k)`. -/
def kap (Φ : LL p U (Kb := Kb)) {n' : ℕ} (v : Fin n' → Kb[X]) : LL p U (Kb := Kb) :=
  ∑ k : Fin n', k1 p U Φ k.val (v k)

/-- `κ(T σ(v)) = τ_0 κ(v)`. -/
theorem kap_tau (hw : 0 < w) (ψ : DrinfeldData Fq Kb) (n' : ℕ) (hn' : n' = w * ψ.r)
    (v : Fin n' → Kb[X]) :
    kap (Sec9Row.Phi p w U ψ) (Matrix.mulVec (tauMat w ψ n') fun a => (v a).map (frobenius Kb p)) =
      single 1 1 * kap (Sec9Row.Phi p w U ψ) v := by
  have hn0 : 0 < n' := hn' ▸ Nat.mul_pos hw ψ.r_pos
  unfold kap
  simp only [Matrix.mulVec, dotProduct]
  simp only [← k1h_apply, map_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [k1h_apply, k1_frob]
  by_cases hc : c.val + 1 < n'
  · simp only [tauMat, hc, ite_true]
    rw [Finset.sum_eq_single ⟨c.val + 1, hc⟩]
    · simp [k1h_apply]
    · intro a _ ha
      have : a.val ≠ c.val + 1 := fun h => ha (Fin.ext h)
      simp [this]
    · simp
  · have hc' : c.val + 1 = n' := by omega
    have hT : ∀ a : Fin n', tauMat w ψ n' a c = C (tau0Coeff w ψ n')⁻¹ *
        ((if a.val = 0 then X else 0) - C (tau0Coeff w ψ a.val)) := by
      intro a
      simp only [tauMat, hc, ite_false]
      by_cases ha : a.val = 0
      · simp [ha, tau0Coeff_zero]
      · simp [ha]
    simp only [hT, k1h_apply]
    rw [Fin.sum_univ_eq_sum_range (fun a => k1 p U (Sec9Row.Phi p w U ψ) a
      (C (tau0Coeff w ψ n')⁻¹ * ((if a = 0 then X else 0) - C (tau0Coeff w ψ a)) *
        (v c).map (frobenius Kb p))) n', hc']
    subst hn'
    exact last_col _ _ _ hn0 (tau0Coeff_top Fq Kb hw ψ) (Phi_expand w hw ψ) _

/-- `κ` is injective. -/
theorem kap_eq_zero (hw : 0 < w) (ψ : DrinfeldData Fq Kb) (n' : ℕ) (hn' : n' = w * ψ.r)
    (v : Fin n' → Kb[X]) (h : kap (Sec9Row.Phi p w U ψ) v = 0) : v = 0 := by
  classical
  have hn0 : 0 < n' := hn' ▸ Nat.mul_pos hw ψ.r_pos
  set N := (Finset.univ.sup fun k => (v k).natDegree) + 1
  have hN : ∀ k, (v k).natDegree < N := fun k =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun k => (v k).natDegree) (Finset.mem_univ k))
  set Q : ℕ → LL p U (Kb := Kb) := fun m => ∑ k : Fin n', single (k.val : ℤ) (ι ((v k).coeff m))
  have hsum : ∑ m ∈ Finset.range N, Q m * (Sec9Row.Phi p w U ψ) ^ m = 0 := by
    rw [← h]; unfold kap k1
    simp only [Q, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.sum_over_range' _ (fun m => by simp [single_zero']) N (hN k)]
  have hQ : ∀ m, PolyB (Q m) (n' - 1) := fun m => by
    refine Finset.sum_induction _ (fun f => PolyB f (n' - 1)) (fun f g hf hg => polyB_add hf hg)
      (polyB_zero _) fun k _ => (polyB_single k.val _).mono (by omega)
  have hP := Sec9Row.polyB_Phi p w U hw ψ
  have htop := Sec9Row.Phi_coeff_top p w U hw ψ
  rw [← hn'] at hP htop
  have hz := horner_zero hn0 hP htop N Q hQ hsum
  funext k
  ext m
  simp only [Pi.zero_apply, Polynomial.coeff_zero]
  rcases lt_or_ge m N with hm | hm
  · have := congrArg (fun f : LL p U (Kb := Kb) => f.coeff (k.val : ℤ)) (hz m hm)
    simp only [Q, coeff_finset_sum, coeff_single, SkewLaurent.coeff_zero, Pi.zero_apply] at this
    rw [Finset.sum_eq_single k (fun j _ hj => by
      rw [if_neg (fun h : (k.val : ℤ) = j.val => hj (Fin.ext (by exact_mod_cast h.symm)))]) (by simp)] at this
    simpa using this
  · exact coeff_eq_zero_of_natDegree_lt (by have := hN k; omega)

theorem kap_mul (Φ : LL p U (Kb := Kb)) {n' : ℕ} (v : Fin n' → Kb[X]) (c e : Kb) (d : Prop)
    [Decidable d] :
    kap Φ (fun a => C c * ((if d then X else 0) - C e) * v a) =
      single 0 (ι c) * ((if d then kap Φ v * Φ else 0) - single 0 (ι e) * kap Φ v) := by
  unfold kap
  split_ifs with hd
  · rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only
    rw [mul_assoc, k1_C_mul, sub_mul, ← k1h_apply, map_sub, k1h_apply, k1h_apply, k1_X_mul,
      k1_C_mul]
  · simp only [zero_sub, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [neg_mul, ← k1h_apply, map_neg, k1h_apply, mul_assoc, k1_C_mul, k1_C_mul]

theorem isPoly_kap (hw : 0 < w) (ψ : DrinfeldData Fq Kb) {n' : ℕ} (v : Fin n' → Kb[X]) :
    (kap (Sec9Row.Phi p w U ψ) v).IsPoly := by
  unfold kap k1
  refine Finset.sum_induction _ (fun f : LL p U (Kb := Kb) => f.IsPoly)
    (fun f g hf hg => isPoly_add hf hg) (fun _ _ => rfl) fun k _ => ?_
  refine Finset.sum_induction _ (fun f : LL p U (Kb := Kb) => f.IsPoly)
    (fun f g hf hg => isPoly_add hf hg) (fun _ _ => rfl) fun m _ => ?_
  exact isPoly_mul (polyB_single _ _).isPoly (isPoly_pow (Sec9Row.isPoly_Phi p w U hw ψ) m)

theorem Emb_zero (hw : 0 < w) : Sec9Row.Emb p w U (0 : ℕ → Kb) = 0 := by
  ext k
  rw [Sec9Row.coeff_Emb p w U hw (0 : ℕ → Kb) 0 (fun _ _ => rfl)]
  simp

theorem single_eq_C_mul_pow (d : ℕ) (a : Kst (Kb := Kb) U) :
    (single (d : ℤ) a : LL p U (Kb := Kb)) = single 0 a * (single 1 1) ^ d := by
  rw [single_one_pow, single_zero_mul_single, mul_one]

end Coord

/-! ## Part B: a polynomial intertwiner between different blocks vanishes -/

section PartB

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type*} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (p : ℕ) [Fact p.Prime] [CharP Kb p] [PerfectRing Kb p] (w : ℕ)

/-- **Part B.** A polynomial matrix `H` with `H T_i = T_j σ(H)` is `0` when there is no nonzero
morphism `ψ_j → ψ_i`. -/
theorem eq_zero_of_intertwiner (hw : 0 < w) (hq : Fintype.card Fq = p ^ w)
    (ψi ψj : DrinfeldData Fq Kb) (hsi : ψi.s = 1) (hsj : ψj.s = 1) (hr : ψi.r = ψj.r)
    (hsep : ∀ b, IsMorphG ψj ψi b → b = 0) (n' : ℕ) (hn' : n' = w * ψi.r)
    (H : Matrix (Fin n') (Fin n') Kb[X])
    (hH : H * tauMat w ψi n' = tauMat w ψj n' * H.map (Polynomial.map (frobenius Kb p))) :
    H = 0 := by
  classical
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hn0 : 0 < n' := hn' ▸ Nat.mul_pos hw ψi.r_pos
  have hn'j : n' = w * ψj.r := hr ▸ hn'
  set col : Fin n' → Fin n' → Kb[X] := fun k a => H a k with hcol
  set Φi := Sec9Row.Phi p w U ψi
  set Φj := Sec9Row.Phi p w U ψj
  set σv : (Fin n' → Kb[X]) → Fin n' → Kb[X] := fun v a => (v a).map (frobenius Kb p)
  -- columns `k < n' - 1`
  have hB1 : ∀ k : Fin n', ∀ hk : k.val + 1 < n',
      col ⟨k.val + 1, hk⟩ = Matrix.mulVec (tauMat w ψj n') (σv (col k)) := by
    intro k hk
    funext a
    have := congrFun (congrFun hH a) k
    simp only [Matrix.mul_apply, Matrix.map_apply] at this
    rw [Finset.sum_eq_single ⟨k.val + 1, hk⟩] at this
    · simpa [tauMat, hk, col, σv, Matrix.mulVec, dotProduct] using this
    · intro d _ hd
      have : d.val ≠ k.val + 1 := fun h => hd (Fin.ext h)
      simp [tauMat, hk, this]
    · simp
  set u := kap Φj (col ⟨0, hn0⟩)
  have hB3 : ∀ k (hk : k < n'), kap Φj (col ⟨k, hk⟩) = (single 1 1) ^ k * u := by
    intro k
    induction k with
    | zero => intro hk; simp [u]
    | succ k ih =>
      intro hk
      rw [show (⟨k + 1, hk⟩ : Fin n') = ⟨(⟨k, by omega⟩ : Fin n').val + 1, hk⟩ from rfl, hB1 _ hk,
        kap_tau w hw ψj n' hn'j, ih (by omega), pow_succ', mul_assoc]
  -- the last column
  have hlast : n' - 1 < n' := by omega
  set β := (tau0Coeff w ψi n')⁻¹
  have hT : ∀ d : Fin n', tauMat w ψi n' d ⟨n' - 1, hlast⟩ = C β *
      ((if d.val = 0 then X else 0) - C (tau0Coeff w ψi d.val)) := by
    intro d
    simp only [tauMat, show ¬ (n' - 1 + 1 < n') by omega, ite_false, β]
    by_cases hd : d.val = 0
    · simp [hd, tau0Coeff_zero]
    · simp [hd]
  have hL : (fun a => (H * tauMat w ψi n') a ⟨n' - 1, hlast⟩) =
      ∑ d : Fin n', fun a => C β * ((if d.val = 0 then X else 0) - C (tau0Coeff w ψi d.val)) *
        col d a := by
    funext a
    simp only [Matrix.mul_apply, Finset.sum_apply, hT, col]
    exact Finset.sum_congr rfl fun d _ => mul_comm _ _
  have hR : (fun a => (tauMat w ψj n' * H.map (Polynomial.map (frobenius Kb p))) a
      ⟨n' - 1, hlast⟩) = Matrix.mulVec (tauMat w ψj n') (σv (col ⟨n' - 1, hlast⟩)) := by
    funext a; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, col, σv]
  have hkapsum : ∀ (t : Finset (Fin n')) (f : Fin n' → Fin n' → Kb[X]),
      kap Φj (∑ d ∈ t, f d) = ∑ d ∈ t, kap Φj (f d) := by
    intro t f
    induction t using Finset.induction_on with
    | empty => simp [kap, ← k1h_apply]
    | insert x t hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, ← ih]
      simp only [kap, Pi.add_apply, k1_add, Finset.sum_add_distrib]
  have heqL := congrArg (kap Φj) (congrArg (fun M => fun a => M a ⟨n' - 1, hlast⟩) hH)
  rw [hL, hR, kap_tau w hw ψj n' hn'j, hB3 _ hlast, hkapsum] at heqL
  have hB3' : ∀ d : Fin n', kap Φj (col d) = (single 1 1) ^ d.val * u := fun d => hB3 d.val d.is_lt
  simp only [kap_mul, hB3'] at heqL
  set T : LL p U (Kb := Kb) := single 1 1
  set b := tau0Coeff w ψi
  have hite : ∑ x : Fin n', (if (x : ℕ) = 0 then T ^ (x : ℕ) * u * Φj else 0) = u * Φj := by
    rw [Finset.sum_eq_single ⟨0, hn0⟩]
    · simp
    · intro x _ hx
      have : (x : ℕ) ≠ 0 := fun h => hx (Fin.ext h)
      simp [this]
    · simp
  set S := ∑ x : Fin n', single 0 (algebraMap Kb (Kst (Kb := Kb) U) (b x)) * (T ^ (x : ℕ) * u)
    with hSdef
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hite] at heqL
  have htop : b n' ≠ 0 := hn' ▸ tau0Coeff_top Fq Kb hw ψi
  have hone : single 0 (algebraMap Kb (Kst (Kb := Kb) U) (b n')) *
      single 0 (algebraMap Kb (Kst (Kb := Kb) U) β) = (1 : LL p U (Kb := Kb)) := by
    rw [single_zero_mul_single, ← map_mul, mul_inv_cancel₀ htop, map_one]
    ext k; simp [coeff_single, SkewLaurent.coeff_one]
  have h1 : u * Φj - S = single 0 (algebraMap Kb (Kst (Kb := Kb) U) (b n')) * (T ^ n' * u) := by
    calc u * Φj - S = (single 0 (algebraMap Kb (Kst (Kb := Kb) U) (b n')) *
          single 0 (algebraMap Kb (Kst (Kb := Kb) U) β)) * (u * Φj - S) := by rw [hone, one_mul]
      _ = _ := by
        rw [mul_assoc, heqL, ← mul_assoc T, ← pow_succ', show n' - 1 + 1 = n' by omega]
  have hint : u * Φj = Φi * u := by
    rw [sub_eq_iff_eq_add'.1 h1]
    have hΦ := Phi_expand (p := p) (U := U) w hw ψi
    rw [← hn'] at hΦ
    rw [show Φi = _ from hΦ, Finset.sum_range_succ, add_mul, Finset.sum_mul]
    congr 1
    · rw [hSdef, Fin.sum_univ_eq_sum_range (fun a => single 0 (algebraMap Kb (Kst (Kb := Kb) U) (b a)) *
        (T ^ a * u)) n']
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [single_eq_C_mul_pow, mul_assoc]
    · rw [single_eq_C_mul_pow, mul_assoc]
  obtain ⟨P', hmor, hemb⟩ := Sec9Row.descend p w U hw hq hsj hsi (isPoly_kap w hw ψj _) hint
  have hu0 : u = 0 := by
    rw [show u = Sec9Row.Emb p w U P' from hemb.symm, hsep P' hmor, Emb_zero w hw]
  have hc0 : col ⟨0, hn0⟩ = 0 := kap_eq_zero w hw ψj n' hn'j _ hu0
  have hall : ∀ k (hk : k < n'), col ⟨k, hk⟩ = 0 := by
    intro k
    induction k with
    | zero => intro hk; exact hc0
    | succ k ih =>
      intro hk
      rw [show (⟨k + 1, hk⟩ : Fin n') = ⟨(⟨k, by omega⟩ : Fin n').val + 1, hk⟩ from rfl, hB1 _ hk,
        ih (by omega)]
      funext a
      simp [σv, Matrix.mulVec, dotProduct]
  refine Matrix.ext fun a k => ?_
  exact congrFun (hall k.val k.is_lt) a

end PartB

/-! ## `lem:homkt` -/

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (Kb : Type*) [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]


theorem homkt_proof : HomktStmt Fq Kb := by
  intro p _ _ _ w G hq hG i j hij hr n' hn' F₀ g hg heq
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h
      have := Fintype.one_lt_card (α := Fq)
      rw [hq, pow_zero] at this
      omega
    · exact h
  have hn0 : 0 < n' := hn' ▸ Nat.mul_pos hw (G.cd.ψ _).r_pos
  by_contra hF
  have hti : tau0Coeff w (G.cd.ψ (G.cd.cls i)) n' ≠ 0 := hn' ▸ tau0Coeff_top Fq Kb hw _
  have htj : tau0Coeff w (G.cd.ψ (G.cd.cls j)) n' ≠ 0 := by
    rw [hn', hr]; exact tau0Coeff_top Fq Kb hw _
  obtain ⟨H, hH0, hH⟩ := exists_poly_intertwiner p _ _ _ _ _
    (tauAdj_mul w _ n' htj hn0) (tauMat_mul_tauAdj w _ n' hti hn0) F₀ hF g hg heq
  exact hH0 (eq_zero_of_intertwiner p w hw hq _ _ (G.cd.ψ_s _) (G.cd.ψ_s _) hr
    (G.cd.sep _ _ (Ne.symm hij)) n' hn' H hH)

end

end ZilberPinkCurves.HomKt
