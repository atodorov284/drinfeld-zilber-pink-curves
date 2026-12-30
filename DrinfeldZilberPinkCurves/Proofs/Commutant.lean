module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkCurves.Infra.Stmts
public import DrinfeldZilberPinkLowDim.Proofs.Sec9Intertwiner
public import DrinfeldZilberPinkLowDim.Proofs.Sec5HahnA
public import DrinfeldZilberPinkLowDim.Infra.ThetaFacts

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# `lem:commutant` (Section 6)

Frozen statement `ZilberPinkCurves.commutant`, discharged by `commutant_proof`.

Route (simpler than the manuscript, which uses the double centralizer theorem): `𝔇` is by definition
the centralizer of the endomorphisms, so `R` commuting with `𝔇` lies in `𝔇`, hence in the centre
of `𝔇`, and the centre clause of `H_ZywinaStruct` identifies it with the closure of `ψ(E)`, which
is `Θ(E_∞)`.

1. `commute_frakD`: `R` commutes with all of `𝔇` (from `H_ZywinaOpen`, as `conj_frakD`).
2. `R` commutes with `𝔽_q`, so only exponents divisible by `w` occur: `R = embedL f`.
3. `f` is central in `𝔇`, so `H_ZywinaStruct` gives approximants `f_N g_N^{-1}`.
4. These come from `c_N ∈ E_λ`, are Cauchy in `E_{λ,∞}`, and the limit `x` has `Θ(x) = f`.
-/

universe u v w

namespace ZilberPinkCurves.Commutant

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec9Draft ZilberPinkLowDim.Sec9Intertwiner ZilberPinkLowDim.Sec5 SkewLaurent

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb] [IsAlgClosed Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (p : ℕ) [Fact p.Prime] [CharP Kb p] [PerfectRing Kb p] (w : ℕ)

/-- **Step 1.** `R` commuting with `ρ(W'')` commutes with `𝔇` (adapted from
`ZilberPinkLowDim.Sec9Intertwiner.conj_frakD`). -/
theorem commute_frakD (hO : H_ZywinaOpen Fq Kb) (hq : Fintype.card Fq = p ^ w)
    (ψ : DrinfeldData Fq Kb) (hs : ψ.s = 1) (hmψ : IsMaxOrder ψ)
    (K : IntermediateField (RatFunc Fq) Kb) (hKf : FiniteDimensional (RatFunc Fq) K)
    (hκ : ∀ j, ψ.κ j ∈ K) (hend : ∀ b : ℕ → Kb, IsMorphG ψ ψ b → ∀ j, b j ∈ K)
    (Z : ℤ → Kb) (hZ : IsAdmissibleSeries ψ K Z)
    (K'' : IntermediateField (RatFunc Fq) Kb) (hKK : K ≤ K'')
    (hK'' : FiniteDimensional (RatFunc Fq) K'') (R : LF p Kb)
    (hcomm : ∀ σ : Kb ≃ₐ[K''] Kb, IsWeilDeg Fq σ 0 →
      R * embedL p w Kb (rho p w Z σ 0) = embedL p w Kb (rho p w Z σ 0) * R) :
    ∀ y ∈ frakD p w ψ, R * embedL p w Kb y = embedL p w Kb y * R := by
  classical
  have hw := w_pos_of_card p w hq
  set emb := embRing (Kb' := Kb) p w Kb hw with hemb
  simp only [embedL_eq p w Kb hw] at hcomm ⊢
  set P : Lk (Kb := Kb) p w → Prop := fun x => R * emb x = emb x * R with hP
  have Pmul : ∀ x y, P x → P y → P (x * y) := by
    intro x y hx hy
    simp only [hP, map_mul] at *
    calc R * (emb x * emb y) = (R * emb x) * emb y := by rw [mul_assoc]
      _ = emb x * (R * emb y) := by rw [hx, mul_assoc]
      _ = emb x * emb y * R := by rw [hy, mul_assoc]
  have Psub : ∀ x y, P x → P y → P (x - y) := by
    intro x y hx hy
    simp only [hP, map_sub, mul_sub, sub_mul] at *
    rw [hx, hy]
  have Pone : P 1 := by simp [hP]
  have Ppow : ∀ x, P x → ∀ n : ℕ, P (x ^ n) := by
    intro x hx n
    induction n with
    | zero => rw [pow_zero]; exact Pone
    | succ n ih => rw [pow_succ]; exact Pmul _ _ ih hx
  have Pinv : ∀ x xi, P x → x * xi = 1 → xi * x = 1 → P xi := by
    intro x xi hx h1 h2
    simp only [hP] at *
    have e1 : emb x * emb xi = 1 := by rw [← map_mul, h1, map_one]
    have e2 : emb xi * emb x = 1 := by rw [← map_mul, h2, map_one]
    calc R * emb xi = (emb xi * emb x) * R * emb xi := by rw [e2, one_mul]
      _ = emb xi * (emb x * R) * emb xi := by simp only [mul_assoc]
      _ = emb xi * (R * emb x) * emb xi := by rw [hx]
      _ = emb xi * R * (emb x * emb xi) := by simp only [mul_assoc]
      _ = emb xi * R := by rw [e1, mul_one]
  have Prho : ∀ σ : Kb ≃ₐ[K''] Kb, IsWeilDeg Fq σ 0 → P (rho p w Z σ 0) := fun σ hσ => hcomm σ hσ
  obtain ⟨PM, hPM⟩ := zywina_open_Lk p w hO hq ψ K hs hmψ hKf hκ hend Z hZ K'' hKK hK''
  have hzS0 := skewOf_adm_ne_zero p w hZ
  obtain ⟨zI, z1, z2⟩ := skew_inv hzS0
  have hbρ : ∀ b ∈ frakD p w ψ, SkewLaurent.IsIntegral b →
      ∃ σ : Kb ≃ₐ[K''] Kb, IsWeilDeg Fq σ 0 ∧ b = PM * (rho p w Z σ 0 - 1) := by
    intro b hb hbi
    obtain ⟨σ, hσ, heq⟩ := hPM b hb hbi
    refine ⟨σ, hσ, ?_⟩
    rw [rho_eq_mul p w _ σ zI z1 z2]
    calc b = b * skewOf Z * zI := by rw [mul_assoc, z1, mul_one]
      _ = _ := by rw [heq, mul_assoc, sub_mul, z1]
  obtain ⟨σ0, hσ0, h0⟩ := hbρ 1 (Subring.one_mem _) (fun k hk => by
    rw [SkewLaurent.coeff_one]; exact if_neg hk.ne')
  set u := rho p w Z σ0 0 - 1 with hu
  have hPM0 : PM ≠ 0 := by rintro rfl; rw [zero_mul] at h0; exact skew_one_ne_zero h0
  obtain ⟨PMi, c1, c2⟩ := skew_inv hPM0
  have huPM : u = PMi := by
    calc u = PMi * PM * u := by rw [c2, one_mul]
      _ = PMi := by rw [mul_assoc, ← h0, mul_one]
  have hPu : P u := Psub _ _ (Prho σ0 hσ0) Pone
  have hPPM : P PM := Pinv u PM hPu (by rw [huPM, c2]) (by rw [huPM, c1])
  have Pint : ∀ b ∈ frakD p w ψ, SkewLaurent.IsIntegral b → P b := by
    intro b hb hbi
    obtain ⟨σ, hσ, rfl⟩ := hbρ b hb hbi
    exact Pmul _ _ hPPM (Psub _ _ (Prho σ hσ) Pone)
  set Φ' := addSkew (Kb := Kb) p w ψ.phiCoeffsG with hΦ'
  have hΦmem : Φ' ∈ frakD p w ψ := phi_mem_frakD p w hq ψ
  have hΦ0 : Φ' ≠ 0 := by
    intro h; have := phi_coeff_r p w ψ; rw [← hΦ', h] at this
    exact ψ.κ_top (by rw [← this]; rfl)
  obtain ⟨ΦI, d1, d2⟩ := skew_inv hΦ0
  have hΦImem : ΦI ∈ frakD p w ψ := mem_centralizer_of_inv hΦmem d1 d2
  have hΦIord : SkewLaurent.OrdGe ψ.r ΦI :=
    SkewLaurent.ordGe_of_mul_eq_one (by rw [phi_coeff_r]; exact ψ.κ_top) (phi_coeff_gt p w ψ) d1
  have hPΦI : P ΦI := Pint ΦI hΦImem (isIntegral_of_ordGe p w (hΦIord.mono (by positivity)))
  have hPΦ : P Φ' := Pinv ΦI Φ' hPΦI d2 d1
  intro y hy
  obtain ⟨B, hB0, hB⟩ := y.bdd_nonneg
  obtain ⟨B', rfl⟩ := Int.eq_ofNat_of_zero_le hB0
  have hyord : SkewLaurent.OrdGe (-(B' : ℤ)) y := fun k hk => hB k (by omega)
  have hpow : SkewLaurent.OrdGe B' (ΦI ^ B') :=
    SkewLaurent.OrdGe.pow (hΦIord.mono (by exact_mod_cast ψ.r_pos)) B'
  have hbint : SkewLaurent.IsIntegral (ΦI ^ B' * y) :=
    isIntegral_of_ordGe p w (by simpa using hpow.mul hyord)
  have hPb : P (ΦI ^ B' * y) :=
    Pint _ (Subring.mul_mem _ (Subring.pow_mem _ hΦImem _) hy) hbint
  have hcomm' : Commute Φ' ΦI := by rw [Commute, SemiconjBy, d1, d2]
  have hyeq : y = Φ' ^ B' * (ΦI ^ B' * y) := by
    rw [← mul_assoc, ← hcomm'.mul_pow, d1, one_pow, one_mul]
  show P y
  rw [hyeq]
  exact Pmul _ _ (Ppow _ hPΦ _) hPb

/-- `Fq → k̄`. -/
def cF (Fq : Type w) [Field Fq] [Fintype Fq] (Kb : Type v) [Field Kb] [Algebra (RatFunc Fq) Kb] :
    Fq →+* Kb :=
  (algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))

/-- If the `p^m`-power map is the identity on `𝔽_q` (`q = p^w`), then `w ∣ m`. -/
theorem dvd_of_frob_id (hq : Fintype.card Fq = p ^ w) (n : ℕ)
    (h : ∀ a : Fq, a ^ (p ^ n) = a) : w ∣ n := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fqˣ)
  have h1 : (g : Fq) ^ (p ^ n) = g := h g
  have hgu : g ^ (p ^ n) = g := Units.ext (by simpa using h1)
  have hpos : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have h2 : g ^ (p ^ n - 1) = 1 := by
    have : g ^ (p ^ n - 1) * g = 1 * g := by
      rw [← pow_succ, Nat.sub_add_cancel hpos, hgu, one_mul]
    exact mul_right_cancel this
  have h3 : orderOf g ∣ p ^ n - 1 := orderOf_dvd_of_pow_eq_one h2
  rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units,
    hq] at h3
  exact (Nat.pow_sub_one_dvd_pow_sub_one_iff (Fact.out : p.Prime).one_lt).mp h3

/-- **Step 2.** `R` commuting with `𝔇` is a series in `τ = τ_0^w`. -/
theorem exists_embedL (hq : Fintype.card Fq = p ^ w) (ψ : DrinfeldData Fq Kb) (R : LF p Kb)
    (hR : ∀ y ∈ frakD p w ψ, R * embedL p w Kb y = embedL p w Kb y * R) :
    ∃ f : Lk (Kb := Kb) p w, R = embedL p w Kb f := by
  classical
  have hw := w_pos_of_card p w hq
  have hemb : ∀ c : Kb, embedL p w Kb (SkewLaurent.C (qFrob (Kb := Kb) p w) c) =
      SkewLaurent.single (s := (frobeniusEquiv Kb p : RingAut Kb)) 0 c := by
    intro c
    rw [embedL_eq p w Kb hw]
    ext n
    rw [embRing_coeff, SkewLaurent.C_apply, SkewLaurent.coeff_single, SkewLaurent.coeff_single]
    by_cases hn : n = 0
    · subst hn; simp
    · have : ¬ (n / w = 0 ∧ (w : ℤ) ∣ n) := by
        rintro ⟨h0, hd⟩
        obtain ⟨k, hk⟩ := hd
        apply hn
        rw [hk, Int.mul_ediv_cancel_left _ (by exact_mod_cast hw.ne')] at h0
        rw [hk, h0, mul_zero]
      rw [if_neg hn]
      split_ifs with h1 h2
      · exact absurd ⟨h2, h1⟩ this
      · simp
      · rfl
  have hcoef : ∀ m : ℤ, R.coeff m ≠ 0 → (w : ℤ) ∣ m := by
    intro m hm
    have key : ∀ a : Fq, ((frobeniusEquiv Kb p : RingAut Kb) ^ m) (cF Fq Kb a) = cF Fq Kb a := by
      intro a
      set c := cF Fq Kb a with hc
      have hfix : qFrob (Kb := Kb) p w c = c := by
        have hpc : a ^ (p ^ w) = a := hq ▸ FiniteField.pow_card a
        rw [qFrob_apply', hc, ← map_pow, hpc]
      have hmem : SkewLaurent.C (qFrob (Kb := Kb) p w) c ∈ frakD p w ψ := by
        rw [frakD, Subring.mem_centralizer_iff]
        intro g _
        exact (C_comm_of_fixed hfix g).symm
      have h := congrArg (fun f : LF p Kb => f.coeff m) (hR _ hmem)
      simp only [hemb, SkewLaurent.coeff_mul_single, SkewLaurent.coeff_single_mul, sub_zero,
        zpow_zero, RingAut.one_apply] at h
      exact mul_left_cancel₀ hm (by rw [h, mul_comm])
    have key2 : ∀ a : Fq, a ^ (p ^ m.natAbs) = a := by
      intro a
      have h1 : ((frobeniusEquiv Kb p : RingAut Kb) ^ m.natAbs) (cF Fq Kb a) = cF Fq Kb a := by
        have hk := key a
        rcases Int.natAbs_eq m with h | h
        · rw [h, zpow_natCast] at hk
          exact hk
        · rw [h] at hk
          have e : (frobeniusEquiv Kb p : RingAut Kb) ^ m.natAbs *
              (frobeniusEquiv Kb p : RingAut Kb) ^ (-(m.natAbs : ℤ)) = 1 := by
            rw [← zpow_natCast, ← zpow_add, add_neg_cancel, zpow_zero]
          calc ((frobeniusEquiv Kb p : RingAut Kb) ^ m.natAbs) (cF Fq Kb a)
              = ((frobeniusEquiv Kb p : RingAut Kb) ^ m.natAbs)
                (((frobeniusEquiv Kb p : RingAut Kb) ^ (-(m.natAbs : ℤ))) (cF Fq Kb a)) := by
                rw [hk]
            _ = cF Fq Kb a := by rw [← RingAut.mul_apply, e]; rfl
      rw [frob_pow_apply, ← map_pow] at h1
      exact (cF Fq Kb).injective h1
    have := dvd_of_frob_id p w hq _ key2
    exact Int.natCast_dvd.mpr this
  refine ⟨skewOf (fun n => R.coeff (w * n)), ?_⟩
  obtain ⟨B, hB⟩ := R.bdd
  have hb : BddAbove (Function.support fun n : ℤ => R.coeff (w * n)) := by
    refine ⟨max B 0, fun n hn => ?_⟩
    by_contra hlt
    apply hn
    apply hB
    have : (1 : ℤ) ≤ w := by exact_mod_cast hw
    nlinarith [le_max_left B 0, le_max_right B 0, not_le.mp hlt]
  ext n
  rw [embedL_eq p w Kb hw, embRing_coeff, skewOf_coeff' _ hb]
  split_ifs with hd
  · obtain ⟨k, hk⟩ := hd
    rw [hk, Int.mul_ediv_cancel_left _ (by exact_mod_cast hw.ne')]
    simp
  · by_contra hne
    exact hd (hcoef n (Ne.symm hne |>.symm))

/-! ### Steps 3-4: from approximants to `Θ(x)` -/

section Theta

variable (G : ProdModule Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
include hG hmax

theorem thetaE_bdd {lam : Fin G.cd.ℓ} (c : G.E lam) :
    BddAbove (Function.support (thetaE G lam c)) := by
  obtain ⟨B, hB⟩ : ∃ B : ℤ, ((Fintype.card Fq : ℝ)) ^ B >
      absE (G.E lam) (c : Kb) ^ (G.cd.ψ lam).r := by
    have hq : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (absE (G.E lam) (c : Kb) ^ (G.cd.ψ lam).r) hq
    exact ⟨n, by rwa [zpow_natCast]⟩
  refine ⟨B, fun k hk => ?_⟩
  by_contra hlt
  apply hk
  refine ThetaFacts.thetaE_eq_zero_of_lt G hG hmax c k ?_
  have hq : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
  exact hB.trans_le (zpow_le_zpow_right₀ hq.le (not_le.mp hlt).le)

/-- `Θ` of a quotient of endomorphism differentials is the quotient of the endomorphisms. -/
theorem theta_ratio (hq : Fintype.card Fq = p ^ w) (lam : Fin G.cd.ℓ) (a b : ℕ → Kb)
    (ha : IsMorphG (G.cd.ψ lam) (G.cd.ψ lam) a) (hb : IsMorphG (G.cd.ψ lam) (G.cd.ψ lam) b)
    (hb0 : b ≠ 0) :
    ∃ c : G.E lam, thetaE G lam c =
      (addSkew p w a * Ring.inverse (addSkew p w b) : Lk (Kb := Kb) p w).coeff := by
  have hs := G.cd.ψ_s lam
  have hb00 : b 0 ≠ 0 := by
    intro h0
    exact hb0 (Sec5PolarProof.endo_eq_of_diff' hb (ZilberPinkLowDim.QuotientProof.isMorphG_zero' _ hs)
      (by simpa using h0))
  have hAm : a 0 ∈ endDiffs (G.cd.ψ lam) := ⟨a, ha, rfl⟩
  have hBm : b 0 ∈ endDiffs (G.cd.ψ lam) := ⟨b, hb, rfl⟩
  let A : G.E lam := ⟨a 0, IntermediateField.subset_adjoin _ _ hAm⟩
  let B : G.E lam := ⟨b 0, IntermediateField.subset_adjoin _ _ hBm⟩
  have hB0 : B ≠ 0 := fun h => hb00 (congrArg Subtype.val h)
  refine ⟨A / B, ?_⟩
  have hBc : B * (A / B) = A := mul_div_cancel₀ A hB0
  have h1 := ThetaFacts.thetaE_mul_endo G hG hmax B (A / B) hBm
  rw [hBc, HahnA.thetaE_of_endo G hG hmax A hAm] at h1
  have hae : endoOf G lam (A : Kb) = a :=
    Sec5PolarProof.endo_eq_of_diff' (Sec5PolarProof.endoOf_spec G lam hAm).1 ha
      (by rw [(Sec5PolarProof.endoOf_spec G lam hAm).2])
  have hbe : endoOf G lam (B : Kb) = b :=
    Sec5PolarProof.endo_eq_of_diff' (Sec5PolarProof.endoOf_spec G lam hBm).1 hb
      (by rw [(Sec5PolarProof.endoOf_spec G lam hBm).2])
  rw [hae, hbe] at h1
  have hbA : BddAbove (Function.support (twOfAdd b)) := by
    obtain ⟨N, hN⟩ := endo_fin hb
    refine bddAbove_of_le' _ N fun k hk => ?_
    simp only [twOfAdd]
    split_ifs with h
    · exact hN _ (by omega)
    · rfl
  have hTb := thetaE_bdd G hG hmax (A / B)
  have h2 : addSkew p w a = addSkew p w b * skewOf (thetaE G lam (A / B)) := by
    have := congrArg (skewOf (s := qFrob (Kb := Kb) p w)) h1
    rw [ZilberPinkLowDim.Sec5.ThetaAlg.skewOf_twMul p hq hbA hTb] at this
    exact this
  have hbne : addSkew p w b ≠ 0 := by
    intro h
    have := congrArg (fun f : Lk (Kb := Kb) p w => f.coeff 0) h
    simp only [addSkew_coeff p w (endo_fin hb), twOfAdd, le_refl, if_true, Int.toNat_zero,
      SkewLaurent.coeff_zero, Pi.zero_apply] at this
    exact hb00 this
  obtain ⟨bi, b1, b2⟩ := skew_inv hbne
  have hcomm := endo_comm' p w (G.cd.ψ lam) hq ha hb
  have h3 : skewOf (thetaE G lam (A / B)) = addSkew p w a * Ring.inverse (addSkew p w b) := by
    rw [ring_inverse_eq b1 b2]
    calc skewOf (thetaE G lam (A / B)) = bi * (addSkew p w b * skewOf (thetaE G lam (A / B))) := by
          rw [← mul_assoc, b2, one_mul]
      _ = bi * addSkew p w a := by rw [← h2]
      _ = addSkew p w a * bi := by
          calc bi * addSkew p w a = bi * addSkew p w a * (addSkew p w b * bi) := by
                rw [b1, mul_one]
            _ = bi * (addSkew p w a * addSkew p w b) * bi := by simp only [mul_assoc]
            _ = bi * (addSkew p w b * addSkew p w a) * bi := by rw [hcomm]
            _ = addSkew p w a * bi := by
                calc bi * (addSkew p w b * addSkew p w a) * bi
                    = (bi * addSkew p w b) * addSkew p w a * bi := by simp only [mul_assoc]
                  _ = addSkew p w a * bi := by rw [b2, one_mul]
  rw [← h3, skewOf_coeff' _ hTb]

/-- **Step 4.** A series in the `τ^{-1}`-adic closure of `ψ(E)` is `Θ(x)` for some `x ∈ E_{λ,∞}`. -/
theorem exists_x (hq : Fintype.card Fq = p ^ w) (lam : Fin G.cd.ℓ) (f : Lk (Kb := Kb) p w)
    (happ : ∀ N : ℤ, ∃ a b : ℕ → Kb, IsMorphG (G.cd.ψ lam) (G.cd.ψ lam) a ∧
      IsMorphG (G.cd.ψ lam) (G.cd.ψ lam) b ∧ b ≠ 0 ∧
      SkewLaurent.OrdGe N (f - addSkew p w a * Ring.inverse (addSkew p w b))) :
    ∃ x : Einf G lam, f = skewOf (thetaCoeff G x) := by
  classical
  have hr : (G.cd.ψ lam).r ≠ 0 := (G.cd.ψ lam).r_pos.ne'
  have hq1 : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
  have hq0 : (0 : ℝ) < Fintype.card Fq := zero_lt_one.trans hq1
  choose a b ha hb hb0 hord using fun N : ℕ => happ (N : ℤ)
  choose c hc using fun N : ℕ => theta_ratio p w G hG hmax hq lam (a N) (b N) (ha N) (hb N) (hb0 N)
  -- coefficients of `Θ(c_N)` agree with `f` in the range `k > -N`
  have hagree : ∀ (N : ℕ) (k : ℤ), -(N : ℤ) < k → thetaE G lam (c N) k = f.coeff k := by
    intro N k hk
    have := hord N k hk
    rw [SkewLaurent.coeff_sub, Pi.sub_apply, sub_eq_zero] at this
    rw [hc N]
    exact this.symm
  -- Cauchy
  have hcauchy : CauchySeq (fun N : ℕ => coeE G (c N)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hεr : 0 < ε ^ (G.cd.ψ lam).r := pow_pos hε _
    obtain ⟨N0, hN0⟩ : ∃ N0 : ℕ, ((Fintype.card Fq : ℝ)⁻¹) ^ N0 < ε ^ (G.cd.ψ lam).r := by
      have := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hq0.le)
        (inv_lt_one_of_one_lt₀ hq1)
      exact (this.eventually (gt_mem_nhds hεr)).exists
    refine ⟨N0, fun m hm n hn => ?_⟩
    rw [dist_eq_norm, ← ThetaFacts.coeE_sub']
    rw [ThetaFacts.norm_coeE']
    by_cases h0 : c m - c n = 0
    · rw [h0]
      simp only [ZeroMemClass.coe_zero]
      have : absE (G.E lam) (0 : Kb) = 0 := by
        simpa using (absE_eq_zero_iff (G.E lam) (0 : G.E lam)).mpr rfl
      rw [this]; exact hε
    · obtain ⟨k, hk, hk0⟩ := ThetaFacts.thetaE_lead G hG hmax (c m - c n) h0
      rw [ThetaFacts.thetaE_sub G hG hmax, Pi.sub_apply] at hk0
      have hkle : k ≤ -(N0 : ℤ) := by
        by_contra hlt
        push_neg at hlt
        apply hk0
        rw [hagree m k (by omega), hagree n k (by omega), sub_self]
      have h1 : absE (G.E lam) ((c m - c n : G.E lam) : Kb) ^ (G.cd.ψ lam).r ≤
          ((Fintype.card Fq : ℝ)⁻¹) ^ N0 := by
        rw [← hk]
        calc (Fintype.card Fq : ℝ) ^ k ≤ (Fintype.card Fq : ℝ) ^ (-(N0 : ℤ)) :=
              zpow_le_zpow_right₀ hq1.le hkle
          _ = ((Fintype.card Fq : ℝ)⁻¹) ^ N0 := by rw [zpow_neg, zpow_natCast, inv_pow]
      have h2 : absE (G.E lam) ((c m - c n : G.E lam) : Kb) ^ (G.cd.ψ lam).r < ε ^ (G.cd.ψ lam).r :=
        h1.trans_lt hN0
      exact lt_of_pow_lt_pow_left₀ _ hε.le h2
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hfun : thetaCoeff G x = f.coeff := by
    funext k
    obtain ⟨ε, hε, hst⟩ := ThetaFacts.thetaCoeff_stab G hG hmax x k
    have hev := (Metric.tendsto_atTop.mp hx) ε hε
    obtain ⟨N1, hN1⟩ := hev
    set N := max N1 (k.natAbs + 1) with hN
    have h1 := hst (c N) (by rw [← dist_eq_norm]; exact hN1 N (le_max_left _ _))
    have hNk : (k.natAbs + 1 : ℤ) ≤ N := by exact_mod_cast le_max_right _ _
    rw [h1, hagree N k (by omega)]
  refine ⟨x, ?_⟩
  rw [hfun, Sec9Intertwiner.skewOf_coeff_self]

end Theta

/-- **`lem:commutant`**, the frozen `ZilberPinkCurves.commutant`. -/
theorem commutant_proof : CommutantStmt Fq Kb := by
  intro p _ _ _ w G hZO hZS hq hG hmax K hK lam Z hZ K'' hKK hK'' R hcomm
  have hw := w_pos_of_card p w hq
  have hs : (G.cd.ψ lam).s = 1 := G.cd.ψ_s lam
  have hR := commute_frakD p w hZO hq (G.cd.ψ lam) hs (hmax lam) K hK.1 (hK.2.1 lam)
    (hK.2.2 lam) Z hZ K'' hKK hK'' R hcomm
  obtain ⟨f, rfl⟩ := exists_embedL p w hq (G.cd.ψ lam) R hR
  have hfc : ∀ y ∈ frakD p w (G.cd.ψ lam), f * y = y * f := by
    intro y hy
    have h := hR y hy
    rw [embedL_eq p w Kb hw, embedL_eq p w Kb hw, ← map_mul, ← map_mul] at h
    exact embRing_injective p w Kb hw h
  have hfm : f ∈ frakD p w (G.cd.ψ lam) := by
    rw [frakD, Subring.mem_centralizer_iff]
    rintro g ⟨e, he, rfl⟩
    refine (hfc _ ?_).symm
    rw [frakD, Subring.mem_centralizer_iff]
    rintro g' ⟨e', he', rfl⟩
    exact endo_comm' p w (G.cd.ψ lam) hq he' he
  have happ := ((hZS p w hq (G.cd.ψ lam) K hs (hmax lam) hK.1 (hK.2.1 lam) (hK.2.2 lam))
    f).mp ⟨hfm, hfc⟩
  obtain ⟨x, hx⟩ := exists_x p w G hG hmax hq lam f happ
  exact ⟨x, by rw [← hx]⟩

end

end ZilberPinkCurves.Commutant
