import Feit.OddDOriginalY0NaturalCoverPairingR67
import Feit.OddDOriginalY1NaturalInverterR67
import Feit.OddDOriginalCentralCharacterTwistsR57

/-! The original odd-c, tau=0, y=1 packet calculation.  The positive Spin
obstruction is formed from the literal S, and its natural image and finite
volume-pairing square are derived.  Uniform actual cover/root/finite-pair
and canonical-family applicability remain explicit.  No inverter, evaluated
charge, fourth-power, coefficient exponent or packet outcome is supplied. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
open Module
namespace Feit.OddDOriginalY1ExceptionalVolumePacketR67
open OddDOriginalY0NaturalCoverPairingR67
open OddDOriginalY1NaturalInverterR67

private theorem natural_obstruction
    {K V C H : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Ring C] [Algebra K C] [Group H]
    (s c : ℕ) (hc : Odd c) (first : Fin (2 * s ^ 2))
    (B : Basis (Index s c) K V) (SO : Subgroup (V ≃ₗ[K] V))
    (iota : V →ₗ[K] C) (cliff : H →* C) (natCover : H →* SO)
    (reflection : Index s c → V ≃ₗ[K] V)
    (hReflection : ∀ i j, reflection i (B j) =
      ((-1 : K) ^ (if i = j then 1 else 0)) • B j)
    (hEvenWord : ∀ word : List (Index s c), ∀ u : H, Even word.length →
      cliff u = (word.map (fun i => iota (B i))).prod →
      (natCover u : V ≃ₗ[K] V) = (word.map reflection).prod)
    (b bPrime : H)
    (hB : cliff b = iota (B (.inl (first, false))) * iota (B (.inl (first, true))))
    (hPrime : cliff bPrime = iota (B (.inl (first, false))) ^ (c % 2) *
      (List.ofFn (fun j => iota (B (.inr (j, true))))).prod)
    (σ : K →+* K) (σV : V →ₛₗ[σ] V) (hσB : ∀ i, σV (B i) = B i)
    (FqNat : SO →* SO)
    (hFqNat : ∀ t : SO, ∀ v : V,
      (FqNat t : V ≃ₗ[K] V) (σV v) = σV ((t : V ≃ₗ[K] V) v))
    (tNat : SO)
    (hSPlus : ∀ i, (tNat : V ≃ₗ[K] V) (B (.inl (i, false))) = B (.inl (i, false)))
    (hSMinus : ∀ i, (tNat : V ≃ₗ[K] V) (B (.inl (i, true))) = -B (.inl (i, true)))
    (hSE : ∀ j, (tNat : V ≃ₗ[K] V) (B (.inr (j, false))) = -B (.inr (j, true)))
    (hSJ : ∀ j, (tNat : V ≃ₗ[K] V) (B (.inr (j, true))) = B (.inr (j, false)))
    (x e : ℕ) (F0Nat FNat : SO →* SO)
    (hF0 : ∀ z : SO, (F0Nat z : V ≃ₗ[K] V) =
      (natCover b : V ≃ₗ[K] V) ^ e * (FqNat z : V ≃ₗ[K] V) *
        ((natCover b : V ≃ₗ[K] V) ^ e)⁻¹)
    (hF : ∀ z : SO, (FNat z : V ≃ₗ[K] V) =
      ((natCover b : V ≃ₗ[K] V) ^ x *
        ((natCover bPrime : V ≃ₗ[K] V) * B.equiv B
          (Equiv.sumCongr (Equiv.prodCongrRight
            (fun _ : Fin (2 * s ^ 2) => Equiv.swap false true)) (Equiv.refl _)))) *
        (F0Nat z : V ≃ₗ[K] V) *
      ((natCover b : V ≃ₗ[K] V) ^ x *
        ((natCover bPrime : V ≃ₗ[K] V) * B.equiv B
          (Equiv.sumCongr (Equiv.prodCongrRight
            (fun _ : Fin (2 * s ^ 2) => Equiv.swap false true)) (Equiv.refl _))))⁻¹) :
    tNat ^ 4 = 1 ∧ ∀ v : V, (FNat tNat : V ≃ₗ[K] V) v = -((tNat : V ≃ₗ[K] V) v) := by
  classical
  have hc1 : c % 2 = 1 := Nat.odd_iff.mp hc
  let P := reflection (.inl (first, false))
  let M := reflection (.inl (first, true))
  let L : V ≃ₗ[K] V := (List.ofFn (fun j : Fin c => reflection (.inr (j, true)))).prod
  let swap : Equiv.Perm (Index s c) := Equiv.sumCongr
    (Equiv.prodCongrRight (fun _ : Fin (2 * s ^ 2) => Equiv.swap false true)) (Equiv.refl _)
  let W : V ≃ₗ[K] V := B.equiv B swap
  let k0 : V ≃ₗ[K] V := P * M
  let h0 : V ≃ₗ[K] V := P * L
  let g0 : V ≃ₗ[K] V := h0 * W
  have word_apply (word : List (Index s c)) (j : Index s c) :
      (word.map reflection).prod (B j) =
        ((-1 : K) ^ ((word.map (fun i => if i = j then 1 else 0)).sum)) • B j := by
    induction word with
    | nil => simp
    | cons i word ih =>
      change reflection i ((word.map reflection).prod (B j)) =
        ((-1 : K) ^ ((if i = j then 1 else 0) +
          (word.map (fun i => if i = j then 1 else 0)).sum)) • B j
      rw [ih, LinearEquiv.map_smul, hReflection, smul_smul, pow_add, mul_comm]
  have hPapply (i : Index s c) : P (B i) =
      if i = .inl (first, false) then -B i else B i := by
    by_cases hi : i = .inl (first, false)
    · subst i; simp [P, hReflection]
    · simp [P, hReflection, hi, Ne.symm hi]
  have hMapply (i : Index s c) : M (B i) =
      if i = .inl (first, true) then -B i else B i := by
    by_cases hi : i = .inl (first, true)
    · subst i; simp [M, hReflection]
    · simp [M, hReflection, hi, Ne.symm hi]
  have hLblock (i : Fin (2 * s ^ 2)) (u : Bool) : L (B (.inl (i, u))) = B (.inl (i, u)) := by
    have he := word_apply (List.ofFn (fun j : Fin c => (.inr (j, true) : Index s c))) (.inl (i, u))
    simpa [L, List.map_ofFn, Function.comp_def, List.sum_ofFn] using he
  have hLE (j : Fin c) : L (B (.inr (j, false))) = B (.inr (j, false)) := by
    have he := word_apply (List.ofFn (fun j : Fin c => (.inr (j, true) : Index s c))) (.inr (j, false))
    simpa [L, List.map_ofFn, Function.comp_def, List.sum_ofFn] using he
  have hLJ (j : Fin c) : L (B (.inr (j, true))) = -B (.inr (j, true)) := by
    have he := word_apply (List.ofFn (fun j : Fin c => (.inr (j, true) : Index s c))) (.inr (j, true))
    simpa [L, List.map_ofFn, Function.comp_def, List.sum_ofFn] using he
  have hWblock (i : Fin (2 * s ^ 2)) (u : Bool) : W (B (.inl (i, u))) = B (.inl (i, !u)) := by
    change B.equiv B swap (B (.inl (i, u))) = _
    rw [B.equiv_apply]
    cases u <;> simp [swap]
  have hWplane (j : Fin c) (u : Bool) : W (B (.inr (j, u))) = B (.inr (j, u)) := by
    change B.equiv B swap (B (.inr (j, u))) = _
    rw [B.equiv_apply]
    rfl
  have hKval : (natCover b : V ≃ₗ[K] V) = k0 := by
    have he := hEvenWord [.inl (first, false), .inl (first, true)] b
      (by norm_num) (by simpa using hB)
    simpa [k0, P, M] using he
  let primeWord : List (Index s c) :=
    .inl (first, false) :: List.ofFn (fun j : Fin c => .inr (j, true))
  have hPrimeEven : Even primeWord.length := by
    rw [Nat.even_iff]
    simp only [primeWord, List.length_cons, List.length_ofFn]
    omega
  have hPrimeWord : cliff bPrime = (primeWord.map (fun i => iota (B i))).prod := by
    simpa [primeWord, hc1, List.map_ofFn, Function.comp_def] using hPrime
  have hHval : (natCover bPrime : V ≃ₗ[K] V) = h0 := by
    have he := hEvenWord primeWord bPrime hPrimeEven hPrimeWord
    simpa [primeWord, List.map_ofFn, Function.comp_def, h0, P, L] using he
  have hkS : Commute k0 (tNat : V ≃ₗ[K] V) := by
    apply B.ext'
    rintro (⟨i, u⟩ | ⟨j, u⟩)
    · cases u <;> by_cases hi : i = first <;>
        simp [k0, LinearEquiv.mul_apply, hPapply, hMapply, hSPlus, hSMinus, hi]
    · cases u <;> simp [k0, LinearEquiv.mul_apply, hPapply, hMapply, hSE, hSJ]
  have hAntiS : ∀ v : V, g0 ((tNat : V ≃ₗ[K] V) v) = -((tNat : V ≃ₗ[K] V) (g0 v)) := by
    have he : g0.toLinearMap.comp (tNat : V ≃ₗ[K] V).toLinearMap =
        -((tNat : V ≃ₗ[K] V).toLinearMap.comp g0.toLinearMap) := by
      apply B.ext
      rintro (⟨i, u⟩ | ⟨j, u⟩)
      · cases u <;> by_cases hi : i = first <;>
          simp [LinearMap.comp_apply, g0, h0, LinearEquiv.mul_apply,
            hWblock, hLblock, hPapply, hSPlus, hSMinus, hi]
      · cases u <;> simp [LinearMap.comp_apply, g0, h0, LinearEquiv.mul_apply,
          hWplane, hLE, hLJ, hPapply, hSE, hSJ]
    intro v
    exact congrArg (fun f : V →ₗ[K] V => f v) he
  have hFqS : FqNat tNat = tNat := by
    apply Subtype.ext
    apply B.ext'
    intro i
    have he := hFqNat tNat (B i)
    rw [hσB] at he
    rcases i with ⟨i, u⟩ | ⟨j, u⟩ <;> cases u <;>
      simpa only [hSPlus, hSMinus, hSE, hSJ, map_neg, hσB] using he
  have hF0S : F0Nat tNat = tNat := by
    apply Subtype.ext
    change (F0Nat tNat : V ≃ₗ[K] V) = (tNat : V ≃ₗ[K] V)
    rw [hF0, hFqS, hKval, (hkS.pow_left e).eq, mul_assoc, mul_inv_cancel, mul_one]
  have hfour : tNat ^ 4 = 1 := by
    apply Subtype.ext
    apply B.ext'
    rintro (⟨i, u⟩ | ⟨j, u⟩) <;> cases u <;>
      simp [pow_succ, LinearEquiv.mul_apply, hSPlus, hSMinus, hSE, hSJ]
  refine ⟨hfour, ?_⟩
  let a : V ≃ₗ[K] V := k0 ^ x * g0
  have ha : ∀ v, a ((tNat : V ≃ₗ[K] V) v) = -((tNat : V ≃ₗ[K] V) (a v)) := by
    intro v
    have hk := congrArg (fun f : V ≃ₗ[K] V => f (g0 v)) (hkS.pow_left x).eq
    change (k0 ^ x) ((tNat : V ≃ₗ[K] V) (g0 v)) =
      (tNat : V ≃ₗ[K] V) ((k0 ^ x) (g0 v)) at hk
    change (k0 ^ x) (g0 ((tNat : V ≃ₗ[K] V) v)) =
      -((tNat : V ≃ₗ[K] V) ((k0 ^ x) (g0 v)))
    rw [hAntiS, map_neg, hk]
  intro v
  have he : (FNat tNat : V ≃ₗ[K] V) = a * (tNat : V ≃ₗ[K] V) * a⁻¹ := by
    rw [hF, hF0S, hKval, hHval]
  rw [he]
  change a ((tNat : V ≃ₗ[K] V) (a⁻¹ v)) = -((tNat : V ≃ₗ[K] V) v)
  rw [ha]
  simp

private theorem finite_volume_pair_square
    {K VD VP CD CP HD HP N : Type*} [Field K]
    [AddCommGroup VD] [Module K VD] [FiniteDimensional K VD]
    [AddCommGroup VP] [Module K VP] [FiniteDimensional K VP]
    [Ring CD] [Algebra K CD] [Ring CP] [Algebra K CP]
    [Group HD] [Group HP] [Group N]
    (n : ℕ) (hn : Odd n)
    (QD : QuadraticForm K VD) (QP : QuadraticForm K VP)
    (BD : Basis (Fin n ⊕ Fin n) K VD) (BP : Basis (Fin n ⊕ Fin n) K VP)
    (SOD : Subgroup (VD ≃ₗ[K] VD)) (SOP : Subgroup (VP ≃ₗ[K] VP))
    (cliffD : HD →* CD) (cliffP : HP →* CP)
    (ID : NaturalCoverInput n QD BD SOD cliffD)
    (IP : NaturalCoverInput n QP BP SOP cliffP)
    (ζ : K) (hζ : IsPrimitiveRoot ζ 8)
    (delta : Subgroup.center HD)
    (hDelta : ∀ v, (ID.natural (delta : HD)).val v = -v)
    (iNZ : Subgroup.center N →* Subgroup.center HP) (omega : Subgroup.center N)
    (E : Basis (Fin (2 * n)) K VP) (hEUnit : ∀ i, QP (E i) = 1)
    (hEOrthogonal : ∀ i j, i ≠ j → QP (E i + E j) = 2)
    (volumeCoeff : Kˣ)
    (hVolume : cliffP (iNZ omega : HP) = algebraMap K CP (volumeCoeff : K) *
      (List.ofFn (fun i => IP.iota (E i))).prod)
    (FZ : Subgroup.center HD →* Subgroup.center HD)
    (finitePair : chargeQuotient FZ →* (Subgroup.center N →* ℂˣ))
    (pair : Subgroup.center HD →* (Subgroup.center N →* ℂˣ))
    (hDescent : pair = finitePair.comp (chargeMap FZ))
    (hCanonical : ∀ (a b : doubledWeights n) (z : Subgroup.center N),
      iNZ z = IP.centreEval (Multiplicative.ofAdd b) →
      (finitePair (chargeMap FZ (ID.centreEval (Multiplicative.ofAdd a))) z : ℂ) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (((∑ i, a.val i * b.val i : ℤ) : ℂ) / 4))) :
    (pair delta omega : ℂ) ^ 2 = -1 := by
  have hneg : (-1 : K) ≠ 1 := by
    have h4 : ζ ^ 4 = -1 :=
      (hζ.pow (by norm_num) (by norm_num : 8 = 4 * 2)).eq_neg_one_of_two_right
    intro h
    exact hζ.pow_ne_one_of_pos_of_lt (by norm_num : (4 : ℕ) ≠ 0)
      (by norm_num : (4 : ℕ) < 8) (h4.trans h)
  rcases ID.centre_surjective delta with ⟨a, ha⟩
  rcases IP.centre_surjective (iNZ omega) with ⟨b, hb⟩
  have hOmega : ∀ v, (IP.natural (iNZ omega : HP)).val v = -v :=
    IP.full_frame_rule E hEUnit hEOrthogonal (iNZ omega : HP) volumeCoeff hVolume
  have haSign : ∀ i, (-1 : K) ^ a.val i = -1 := by
    intro i
    have he := congrArg (fun e : SOD => e.val (BD (.inl i))) (ID.cover_square a)
    rw [ha, hDelta, ID.torus_left] at he
    have h := congrArg (fun v : VD => (BD.repr v) (.inl i)) he
    simpa using h.symm
  have hbSign : ∀ i, (-1 : K) ^ b.val i = -1 := by
    intro i
    have he := congrArg (fun e : SOP => e.val (BP (.inl i))) (IP.cover_square b)
    rw [hb, hOmega, IP.torus_left] at he
    have h := congrArg (fun v : VP => (BP.repr v) (.inl i)) he
    simpa using h.symm
  have haOdd : ∀ i, Odd (a.val i) := by
    intro i
    apply Int.not_even_iff_odd.mp
    intro he
    have h := haSign i
    rw [he.neg_one_zpow] at h
    exact hneg h.symm
  have hbOdd : ∀ i, Odd (b.val i) := by
    intro i
    apply Int.not_even_iff_odd.mp
    intro he
    have h := hbSign i
    rw [he.neg_one_zpow] at h
    exact hneg h.symm
  choose u hu using fun i => odd_iff_exists_bit1.mp (haOdd i)
  choose v hv using fun i => odd_iff_exists_bit1.mp (hbOdd i)
  rcases odd_iff_exists_bit1.mp hn with ⟨r, hr⟩
  have hrZ : (n : ℤ) = 2 * (r : ℤ) + 1 := by exact_mod_cast hr
  let k : ℤ := (∑ i, (2 * u i * v i + u i + v i)) + r
  have hdot : (∑ i, a.val i * b.val i) = 2 * k + 1 := by
    have hterm : ∀ i, a.val i * b.val i = 2 * (2 * u i * v i + u i + v i) + 1 := by
      intro i
      rw [hu i, hv i]
      ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hrZ]
    dsimp [k]
    ring
  have hPair := hCanonical a b omega hb.symm
  rw [ha] at hPair
  have hPair' : (pair delta omega : ℂ) = Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I * (((∑ i, a.val i * b.val i : ℤ) : ℂ) / 4)) := by
    simpa only [hDescent, MonoidHom.comp_apply] using hPair
  rw [hPair', pow_two, ← Complex.exp_add]
  have he : Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I * (((∑ i, a.val i * b.val i : ℤ) : ℂ) / 4) +
       2 * (Real.pi : ℂ) * Complex.I * (((∑ i, a.val i * b.val i : ℤ) : ℂ) / 4)) =
      Complex.exp ((Real.pi : ℂ) * Complex.I) := by
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    refine ⟨k, ?_⟩
    rw [hdot]
    push_cast
    ring
  exact he.trans Complex.exp_pi_mul_I

/-- The original exceptional branch, with its actual positive obstruction and
finite rational-centre pairing.  The two intermediate outcomes are proved by
the private helpers and consumed here on the literal original maps. -/
theorem original_exceptional_volume_packet
    {K VD VP CD CP HD HP D Dtilde G HO HJ O J : Type*}
    [Field K] [AddCommGroup VD] [Module K VD] [FiniteDimensional K VD]
    [AddCommGroup VP] [Module K VP] [FiniteDimensional K VP]
    [Ring CD] [Algebra K CD] [Ring CP] [Algebra K CP]
    [Group HD] [Group HP] [Group D] [Group Dtilde]
    [Group G] [Finite G] [Group HO] [Group HJ]
    (p f s c x : ℕ) [Fact p.Prime] [ExpChar K p]
    (hs : 2 ≤ s) (hc : Odd c) (hCuspidal : (s + c) % 2 = 0)
    (ζ : K) (hζ : IsPrimitiveRoot ζ 8) (hq : Odd (p ^ f))
    (first : Fin (2 * s ^ 2))
    (QD : QuadraticForm K VD) (QP : QuadraticForm K VP)
    (BD : Basis (Fin (2 * s ^ 2 + c) ⊕ Fin (2 * s ^ 2 + c)) K VD)
    (BP : Basis (Fin (2 * s ^ 2 + c) ⊕ Fin (2 * s ^ 2 + c)) K VP)
    (SOD : Subgroup (VD ≃ₗ[K] VD)) (SOP : Subgroup (VP ≃ₗ[K] VP))
    (cliffD : HD →* CD) (cliffP : HP →* CP)
    (hCliffD : Function.Injective cliffD) (hCliffP : Function.Injective cliffP)
    (ID : NaturalCoverInput (2 * s ^ 2 + c) QD BD SOD cliffD)
    (IP : NaturalCoverInput (2 * s ^ 2 + c) QP BP SOP cliffP)
    (B : Basis (Index s c) K VD)
    (hQdiagonal : ∀ v, QD v = ∑ i, (B.repr v i) ^ 2)
    (reflection : Index s c → VD ≃ₗ[K] VD)
    (hReflection : ∀ i j, reflection i (B j) =
      ((-1 : K) ^ (if i = j then 1 else 0)) • B j)
    (hEvenWord : ∀ word : List (Index s c), ∀ u : HD, Even word.length →
      cliffD u = (word.map (fun i => ID.iota (B i))).prod →
      (ID.natural u : VD ≃ₗ[K] VD) = (word.map reflection).prod)
    (b bPrime T : HD) (R : Fin c → HD)
    (hB : cliffD b = ID.iota (B (.inl (first, false))) * ID.iota (B (.inl (first, true))))
    (hPrime : cliffD bPrime = ID.iota (B (.inl (first, false))) ^ (c % 2) *
      (List.ofFn (fun j => ID.iota (B (.inr (j, true))))).prod)
    (hT : cliffD T = (List.ofFn (fun i => ID.iota (B (.inl (i, true))))).prod)
    (hFactor : ∀ j, cliffD (R j) = algebraMap K CD ((ζ + ζ⁻¹)⁻¹) *
      (1 + ID.iota (B (.inr (j, false))) * ID.iota (B (.inr (j, true)))))
    (sigmaScalar : K →+* K) (hSigma : ∀ u, sigmaScalar u = u ^ (p ^ f))
    (sigmaV : VD →ₛₗ[sigmaScalar] VD) (hSigmaB : ∀ i, sigmaV (B i) = B i)
    (FqNat F0Nat FNat : SOD →* SOD) (FH : HD →* HD)
    (hFqNat : ∀ t : SOD, ∀ v : VD,
      (FqNat t : VD ≃ₗ[K] VD) (sigmaV v) = sigmaV ((t : VD ≃ₗ[K] VD) v))
    (hSpinNatural : ∀ h, ID.natural (FH h) = FNat (ID.natural h))
    (tNat : SOD) (hS : ID.natural (T * (List.ofFn R).prod) = tNat)
    (hSPlus : ∀ i, (tNat : VD ≃ₗ[K] VD) (B (.inl (i, false))) = B (.inl (i, false)))
    (hSMinus : ∀ i, (tNat : VD ≃ₗ[K] VD) (B (.inl (i, true))) = -B (.inl (i, true)))
    (hSE : ∀ j, (tNat : VD ≃ₗ[K] VD) (B (.inr (j, false))) = -B (.inr (j, true)))
    (hSJ : ∀ j, (tNat : VD ≃ₗ[K] VD) (B (.inr (j, true))) = B (.inr (j, false)))
    (hF0 : ∀ z : SOD, (F0Nat z : VD ≃ₗ[K] VD) =
      (ID.natural b : VD ≃ₗ[K] VD) ^ (s ^ 2 * (((p ^ f - 1) / 2) % 2)) *
        (FqNat z : VD ≃ₗ[K] VD) *
      ((ID.natural b : VD ≃ₗ[K] VD) ^ (s ^ 2 * (((p ^ f - 1) / 2) % 2)))⁻¹)
    (hF : ∀ z : SOD, (FNat z : VD ≃ₗ[K] VD) =
      ((ID.natural b : VD ≃ₗ[K] VD) ^ x *
        ((ID.natural bPrime : VD ≃ₗ[K] VD) * B.equiv B
          (Equiv.sumCongr (Equiv.prodCongrRight
            (fun _ : Fin (2 * s ^ 2) => Equiv.swap false true)) (Equiv.refl _)))) *
        (F0Nat z : VD ≃ₗ[K] VD) *
      ((ID.natural b : VD ≃ₗ[K] VD) ^ x *
        ((ID.natural bPrime : VD ≃ₗ[K] VD) * B.equiv B
          (Equiv.sumCongr (Equiv.prodCongrRight
            (fun _ : Fin (2 * s ^ 2) => Equiv.swap false true)) (Equiv.refl _))))⁻¹)
    (piNat : SOD →* D) (piSC : HD →* D)
    (hNaturalDualSquare : piNat.comp ID.natural = piSC)
    (hKernelCentral : ∀ h, piSC h = 1 → h ∈ Subgroup.center HD)
    (hPiMinus : ∀ z : SOD, (∀ v : VD, (z : VD ≃ₗ[K] VD) v = -v) → piNat z = 1)
    (F : D →* D) (hSpinDual : ∀ h, piSC (FH h) = F (piSC h))
    (sDual : D) (hParameter : piNat tNat = sDual)
    (N : Subgroup G) [N.Normal] (chi : Irr N)
    (z0 omega : Subgroup.center N) (hz02 : z0 ^ 2 = 1) (hz0ne : z0 ≠ 1)
    (iN : N →* HP) (hInjectiveN : Function.Injective iN)
    (FPrimal : HP →* HP)
    (hFixedPointsN : ∀ h, FPrimal h = h ↔ ∃ n : N, iN n = h)
    (iNZ : Subgroup.center N →* Subgroup.center HP)
    (hCentreInclusion : ∀ z : Subgroup.center N, (iNZ z : HP) = iN (z : N))
    (E : Basis (Fin (2 * (2 * s ^ 2 + c))) K VP)
    (hEUnit : ∀ i, QP (E i) = 1)
    (hEOrthogonal : ∀ i j, i ≠ j → QP (E i + E j) = 2)
    (volumeCoeff : Kˣ)
    (hVolume : cliffP (iN (omega : N)) = algebraMap K CP (volumeCoeff : K) *
      (List.ofFn (fun i => IP.iota (E i))).prod)
    (FZ : Subgroup.center HD →* Subgroup.center HD)
    (hCentralFrobenius : ∀ z : Subgroup.center HD, (FZ z : HD) = FH (z : HD))
    (rootFDual rootFPrimal : doubledWeights (2 * s ^ 2 + c) →+ doubledWeights (2 * s ^ 2 + c))
    (hRootFDual : ∀ a, FZ (ID.centreEval (Multiplicative.ofAdd a)) =
      ID.centreEval (Multiplicative.ofAdd (rootFDual a)))
    (hRootFPrimal : ∀ a, FPrimal (IP.centreEval (Multiplicative.ofAdd a) : HP) =
      (IP.centreEval (Multiplicative.ofAdd (rootFPrimal a)) : HP))
    (hRootFAdjoint : ∀ a d : doubledWeights (2 * s ^ 2 + c),
      (∑ i, (rootFDual a).val i * d.val i) =
      ∑ i, a.val i * (rootFPrimal d).val i)
    (finitePair : chargeQuotient FZ →* (Subgroup.center N →* ℂˣ))
    (pair : Subgroup.center HD →* (Subgroup.center N →* ℂˣ))
    (hDescent : pair = finitePair.comp (chargeMap FZ))
    (hCanonical : ∀ (a d : doubledWeights (2 * s ^ 2 + c)) (z : Subgroup.center N),
      iNZ z = IP.centreEval (Multiplicative.ofAdd d) →
      (finitePair (chargeMap FZ (ID.centreEval (Multiplicative.ofAdd a))) z : ℂ) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (((∑ i, a.val i * d.val i : ℤ) : ℂ) / 4)))
    (hDuality : ∀ z : Subgroup.center HD,
      (z : HD) = FH (T * (List.ofFn R).prod) * (T * (List.ofFn R).prod)⁻¹ →
      chi.realization.centralCharacter = pair z)
    (Ftilde : Dtilde →* Dtilde) (q : Dtilde →* D)
    (hqF : ∀ z, q (Ftilde z) = F (q z))
    (sTilde : Dtilde) (hqs : q sTilde = sDual) (hFsTilde : Ftilde sTilde = sTilde)
    (Rfixed : Subgroup Dtilde) (hRfixed : ∀ z, z ∈ Rfixed ↔ Ftilde z = z)
    (orthogonal : O → Irr HO) (typeA : J → Irr HJ)
    (hOrthogonal : Function.Injective orthogonal) (hTypeA : Function.Injective typeA)
    (cusp : O) (staircase : J)
    (hCuspRat : ∀ z, ∃ a : ℚ, orthogonal cusp z = (a : ℂ))
    (hStaircaseRat : ∀ z, ∃ a : ℚ, typeA staircase z = (a : ℂ))
    (coefficientO : (ℂ ≃ₐ[ℚ] ℂ) → O → O) (coefficientJ : (ℂ ≃ₐ[ℚ] ℂ) → J → J)
    (hCoefficientO : ∀ tau label z, orthogonal (coefficientO tau label) z = tau (orthogonal label z))
    (hCoefficientJ : ∀ tau label z, typeA (coefficientJ tau label) z = tau (typeA label z))
    (lineEquiv : ↥(q.ker ⊓ Rfixed) ≃* (G ⧸ N →* ℂˣ))
    (character : Dtilde → O × J → Irr G)
    (hG : BrauerRealisationInput G) (hN : BrauerRealisationInput N)
    (hcomplex : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      ∃ tau : ℂ ≃ₐ[ℚ] ℂ, ∀ z : cyclotomicClosure, (sigma z : ℂ) = tau (z : ℂ))
    (hSV : ∀ (sigma0 : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
      (tau0 : ℂ ≃ₐ[ℚ] ℂ) (r : ℕ),
      (∀ z : cyclotomicClosure, (sigma0 z : ℂ) = tau0 (z : ℂ)) →
      Nat.Coprime r (Monoid.exponent G) →
      (∀ z : cyclotomicClosure, z ^ Monoid.exponent G = 1 → sigma0 z = z ^ r) →
      ∀ label, Irr.galoisConjugate hG sigma0 (character sTilde label) =
        character (sTilde ^ r) (coefficientO tau0 label.1, coefficientJ tau0 label.2))
    (hCentral : ∀ z : ↥(q.ker ⊓ Rfixed), ∀ label,
      character (sTilde * z) label =
        (character sTilde label).twist ((lineEquiv z).comp (QuotientGroup.mk' N)))
    (rho : Irr G) (hrho : rho = character sTilde (cusp, staircase))
    (hchi : Irr.LiesAbove N.subtype chi rho)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hfix : ∀ z : Subgroup.center N,
      sigma (LinearCharacterGalois.closure chi.realization.centralCharacter z : cyclotomicClosure) =
        (LinearCharacterGalois.closure chi.realization.centralCharacter z : cyclotomicClosure)) :
    (chi.realization.centralCharacter omega : ℂ) ^ 2 = -1 ∧
      ∃ exponent : ℕ, Odd exponent ∧ Nat.Coprime exponent (Monoid.exponent G) ∧
        exponent % 4 = 1 ∧ sDual ^ exponent = sDual ∧
        ∃ nu : G →* ℂˣ, (∀ n : N, nu n = 1) ∧
          Irr.galoisConjugate hG sigma rho = rho.twist nu ∧
          (∀ psi : Irr N, Irr.LiesAbove N.subtype (Irr.galoisConjugate hN sigma psi) rho ↔
            Irr.LiesAbove N.subtype psi rho) ∧
          Irr.LiesAbove N.subtype (Irr.galoisConjugate hN sigma chi) rho := by
  have hNat := natural_obstruction s c hc first B SOD ID.iota cliffD ID.natural
    reflection hReflection hEvenWord b bPrime hB hPrime sigmaScalar sigmaV hSigmaB
    FqNat hFqNat tNat hSPlus hSMinus hSE hSJ x
    (s ^ 2 * (((p ^ f - 1) / 2) % 2)) F0Nat FNat hF0 hF
  have hs4 : sDual ^ 4 = 1 := by
    simpa only [map_pow, hParameter, map_one] using congrArg piNat hNat.1
  let S : HD := T * (List.ofFn R).prod
  let deltaRaw : HD := FH S * S⁻¹
  have hNatDelta : ∀ v : VD, (ID.natural deltaRaw : VD ≃ₗ[K] VD) v = -v := by
    have he : ID.natural deltaRaw = FNat tNat * tNat⁻¹ := by
      dsimp [deltaRaw, S]
      rw [map_mul, map_inv, hSpinNatural, hS]
    intro v
    rw [he]
    change (FNat tNat : VD ≃ₗ[K] VD) ((tNat⁻¹ : VD ≃ₗ[K] VD) v) = -v
    rw [hNat.2]
    simp
  have hKer : piSC deltaRaw = 1 := by
    rw [← hNaturalDualSquare, MonoidHom.comp_apply]
    exact hPiMinus (ID.natural deltaRaw) hNatDelta
  let delta : Subgroup.center HD := ⟨deltaRaw, hKernelCentral deltaRaw hKer⟩
  have hn : Odd (2 * s ^ 2 + c) := by
    rcases hc with ⟨d, hd⟩
    refine ⟨s ^ 2 + d, ?_⟩
    omega
  have hVolume' : cliffP (iNZ omega : HP) = algebraMap K CP (volumeCoeff : K) *
      (List.ofFn (fun i => IP.iota (E i))).prod := by
    rw [hCentreInclusion]
    exact hVolume
  have hPairSquare := finite_volume_pair_square (2 * s ^ 2 + c) hn
    QD QP BD BP SOD SOP cliffD cliffP ID IP ζ hζ delta hNatDelta
    iNZ omega E hEUnit hEOrthogonal volumeCoeff hVolume' FZ finitePair pair hDescent hCanonical
  have hChargeSquare : (chi.realization.centralCharacter omega : ℂ) ^ 2 = -1 := by
    rw [hDuality delta rfl]
    exact hPairSquare
  obtain ⟨tau, hcompat⟩ := hcomplex sigma
  obtain ⟨exponent, hOddExponent, hcop, hpower, hanchor, hanchorPower⟩ :=
    OddDOriginalCentralCharacterTwistsR57.central_character_power_data
      N chi z0 omega hz02 hz0ne sigma tau hcompat hfix
  have hValuePower : (chi.realization.centralCharacter omega : ℂ) ^ exponent =
      (chi.realization.centralCharacter omega : ℂ) := hanchorPower.symm.trans hanchor
  have hmod : exponent % 4 = 1 := by
    let v : ℂ := chi.realization.centralCharacter omega
    have hv2 : v ^ 2 = -1 := hChargeSquare
    have hp : (v - Complex.I) * (v + Complex.I) = 0 := by
      calc
        (v - Complex.I) * (v + Complex.I) = v ^ 2 - Complex.I ^ 2 := by ring
        _ = 0 := by rw [hv2, Complex.I_sq]; ring
    rcases mul_eq_zero.mp hp with hm | hp
    · have hv : v = Complex.I := sub_eq_zero.mp hm
      exact OddDOriginalRationalPowerR57.original_charge_exponent 0 1 exponent (by decide)
        v (by simpa using hv) hValuePower
    · have hv : v = -Complex.I := by linear_combination hp
      exact OddDOriginalRationalPowerR57.original_charge_exponent 1 1 exponent (by decide)
        v (by simpa using hv) hValuePower
  have hsb : sDual ^ exponent = sDual := by
    rw [pow_eq_pow_mod exponent hs4, hmod, pow_one]
  let zRaw : Dtilde := sTilde⁻¹ * sTilde ^ exponent
  have hqz : q zRaw = 1 := by
    dsimp only [zRaw]
    rw [map_mul, map_inv, map_pow, hqs, hsb, inv_mul_cancel]
  have hFz : Ftilde zRaw = zRaw := by
    dsimp only [zRaw]
    rw [map_mul, map_inv, map_pow, hFsTilde]
  let z : ↥(q.ker ⊓ Rfixed) := ⟨zRaw, hqz, (hRfixed zRaw).mpr hFz⟩
  have hprod : sTilde * (z : Dtilde) = sTilde ^ exponent := by
    change sTilde * (sTilde⁻¹ * sTilde ^ exponent) = sTilde ^ exponent
    rw [← mul_assoc, mul_inv_cancel, one_mul]
  have hCusp := OddDEqualCuspLabelInvarianceR57.coefficient_cusp_fixed
    orthogonal hOrthogonal tau (coefficientO tau) (hCoefficientO tau) cusp hCuspRat
  have hStaircase := OddDEqualCuspLabelInvarianceR57.coefficient_staircase_fixed
    typeA hTypeA tau (coefficientJ tau) (hCoefficientJ tau) staircase hStaircaseRat
  let nu : G →* ℂˣ := (lineEquiv z).comp (QuotientGroup.mk' N)
  have hnu : ∀ n : N, nu n = 1 := by
    intro n
    change lineEquiv z ((n : G) : G ⧸ N) = 1
    rw [(QuotientGroup.eq_one_iff (n : G)).mpr n.property, map_one]
  have htwist : Irr.galoisConjugate hG sigma rho = rho.twist nu := by
    rw [hrho]
    have hc0 := hCentral z (cusp, staircase)
    rw [hprod] at hc0
    have hsv := hSV sigma tau exponent hcompat hcop hpower (cusp, staircase)
    rw [hCusp, hStaircase] at hsv
    exact hsv.trans hc0
  have hpacket := OriginalCentralTwistPacketR57.liesAbove_iff N hG hN sigma rho nu hnu htwist
  exact ⟨hChargeSquare, exponent, hOddExponent, hcop, hmod, hsb,
    nu, hnu, htwist, hpacket, (hpacket chi).mpr hchi⟩

end Feit.OddDOriginalY1ExceptionalVolumePacketR67

