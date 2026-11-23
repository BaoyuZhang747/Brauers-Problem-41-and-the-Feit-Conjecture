import Feit.OddDOriginalY0FixedCentreR67
import Feit.OddDOriginalY1NaturalInverterR67
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.NoncommRing

/-! The ordered original y0 Spin word on its actual orthonormal natural
basis. The chosen natural parameter has its original eigenbasis action;
the action of the Spin word and its projection are conclusions. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators Matrix
open Module Polynomial
namespace Feit.OddDOriginalY0OrderedSpinProjectionR69
open OddDOriginalY0NaturalCoverPairingR67

local macro "cachedReflectionWord" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY1NaturalInverterR67
    `Feit.OddDOriginalY1NaturalInverterR67.reflection_word_apply)).raw⟩

abbrev Index (s c : ℕ) := (Fin (2 * s ^ 2) × Bool) ⊕ (Fin c × Bool)

private theorem plane_left {K C : Type*} [Field K] [Ring C] [Algebra K C]
    (a : K) (e j : C) (he : e * e = 1) (hj : j * j = 1)
    (hej : e * j = -(j * e)) :
    (algebraMap K C a * (1 + e * j)) * e =
      (-j) * (algebraMap K C a * (1 + e * j)) := by
  have hje : j * e = -(e * j) := by
    simpa only [neg_neg] using (congrArg Neg.neg hej).symm
  have hwe : (e * j) * e = -j := by
    calc
      (e * j) * e = e * (j * e) := mul_assoc _ _ _
      _ = e * (-(e * j)) := by rw [hje]
      _ = -((e * e) * j) := by noncomm_ring
      _ = -j := by rw [he, one_mul]
  have hjw : j * (e * j) = -e := by
    calc
      j * (e * j) = (j * e) * j := (mul_assoc _ _ _).symm
      _ = (-(e * j)) * j := by rw [hje]
      _ = -(e * (j * j)) := by noncomm_ring
      _ = -e := by rw [hj, mul_one]
  have hbase : (1 + e * j) * e = (-j) * (1 + e * j) := by
    rw [add_mul, one_mul, hwe, mul_add, mul_one, neg_mul, hjw]
    simpa only [neg_neg] using (add_comm e (-j))
  calc
    (algebraMap K C a * (1 + e * j)) * e =
        algebraMap K C a * ((1 + e * j) * e) := mul_assoc _ _ _
    _ = algebraMap K C a * ((-j) * (1 + e * j)) := by rw [hbase]
    _ = (-j) * (algebraMap K C a * (1 + e * j)) := by
      rw [← mul_assoc, Algebra.commutes a (-j), mul_assoc]

private theorem plane_right {K C : Type*} [Field K] [Ring C] [Algebra K C]
    (a : K) (e j : C) (he : e * e = 1) (hj : j * j = 1) :
    (algebraMap K C a * (1 + e * j)) * j =
      e * (algebraMap K C a * (1 + e * j)) := by
  have hwj : (e * j) * j = e := by rw [mul_assoc, hj, mul_one]
  have hew : e * (e * j) = j := by rw [← mul_assoc, he, one_mul]
  have hbase : (1 + e * j) * j = e * (1 + e * j) := by
    rw [add_mul, one_mul, hwj, mul_add, mul_one, hew]
    exact add_comm _ _
  calc
    (algebraMap K C a * (1 + e * j)) * j =
        algebraMap K C a * ((1 + e * j) * j) := mul_assoc _ _ _
    _ = algebraMap K C a * (e * (1 + e * j)) := by rw [hbase]
    _ = e * (algebraMap K C a * (1 + e * j)) := by
      rw [← mul_assoc, Algebra.commutes a e, mul_assoc]

private theorem plane_other {K C : Type*} [Field K] [Ring C] [Algebra K C]
    (a : K) (e j v : C) (hev : e * v = -(v * e)) (hjv : j * v = -(v * j)) :
    (algebraMap K C a * (1 + e * j)) * v =
      v * (algebraMap K C a * (1 + e * j)) := by
  have hw : (e * j) * v = v * (e * j) := by
    calc
      (e * j) * v = e * (j * v) := mul_assoc _ _ _
      _ = e * (-(v * j)) := by rw [hjv]
      _ = -(e * v) * j := by noncomm_ring
      _ = -(-(v * e)) * j := by rw [hev]
      _ = v * (e * j) := by noncomm_ring
  have hbase : (1 + e * j) * v = v * (1 + e * j) := by
    rw [add_mul, one_mul, hw, mul_add, mul_one]
  calc
    (algebraMap K C a * (1 + e * j)) * v =
        algebraMap K C a * ((1 + e * j) * v) := mul_assoc _ _ _
    _ = algebraMap K C a * (v * (1 + e * j)) := by rw [hbase]
    _ = v * (algebraMap K C a * (1 + e * j)) := by
      rw [← mul_assoc, Algebra.commutes a v, mul_assoc]

private theorem natural_of_intertwining
    {K V C H : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Ring C] [Algebra K C] [Group H]
    (iota : V →ₗ[K] C) (hiota : Function.Injective iota)
    (cliff : H →* C) (SO : Subgroup (V ≃ₗ[K] V)) (natural : H →* SO)
    (haction : ∀ h v, iota ((natural h).val v) = cliff h * iota v * cliff h⁻¹)
    (h : H) (v w : V) (he : cliff h * iota v = iota w * cliff h) :
    (natural h).val v = w := by
  apply hiota
  calc
    iota ((natural h).val v) = cliff h * iota v * cliff h⁻¹ := haction h v
    _ = (iota w * cliff h) * cliff h⁻¹ := by rw [he]
    _ = iota w := by rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

private theorem ordered_planes_apply
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {c : ℕ} (R : Fin c → V ≃ₗ[K] V) (E J : Fin c → V)
    (hE : ∀ j, R j (E j) = -J j) (hJ : ∀ j, R j (J j) = E j)
    (hOtherE : ∀ i j, i ≠ j → R i (E j) = E j)
    (hOtherJ : ∀ i j, i ≠ j → R i (J j) = J j)
    (L : List (Fin c)) (hL : L.Nodup) (j : Fin c) :
    (L.map R).prod (E j) = (if j ∈ L then -J j else E j) ∧
    (L.map R).prod (J j) = (if j ∈ L then E j else J j) := by
  revert hL
  induction L with
  | nil => intro hL; simp
  | cons i L ih =>
    intro hL
    obtain ⟨hi, hL⟩ := List.nodup_cons.mp hL
    obtain ⟨hEL, hJL⟩ := ih hL
    by_cases hij : i = j
    · subst i
      constructor <;>
        simp [List.map_cons, List.prod_cons, LinearEquiv.mul_apply, hEL, hJL, hi, hE, hJ]
    · by_cases hj : j ∈ L
      · constructor <;>
          simp [List.map_cons, List.prod_cons, LinearEquiv.mul_apply, hEL, hJL,
            hj, hij, Ne.symm hij, hOtherE i j hij, hOtherJ i j hij]
      · constructor <;>
          simp [List.map_cons, List.prod_cons, LinearEquiv.mul_apply, hEL, hJL,
            hj, hij, Ne.symm hij, hOtherE i j hij, hOtherJ i j hij]

/-- The ordered original Spin word projects to the SAME natural and dual
parameter. All selected factor actions are derived from its literal word. -/
theorem original_ordered_spin_projection
    {K V C H D : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Ring C] [Algebra K C] [Group H] [Group D]
    (s c : ℕ) (B : Basis (Index s c) K V)
    (iota : V →ₗ[K] C) (hiota : Function.Injective iota)
    (hSquare : ∀ i, iota (B i) * iota (B i) = 1)
    (hAnti : ∀ i j, i ≠ j → iota (B i) * iota (B j) = -(iota (B j) * iota (B i)))
    (cliff : H →* C) (SO : Subgroup (V ≃ₗ[K] V)) (natural : H →* SO)
    (hNatural : ∀ h v, iota ((natural h).val v) = cliff h * iota v * cliff h⁻¹)
    (reflection : Index s c → V ≃ₗ[K] V)
    (hReflection : ∀ i j, reflection i (B j) =
      ((-1 : K) ^ (if i = j then 1 else 0)) • B j)
    (hEvenWord : ∀ word : List (Index s c), ∀ h : H, Even word.length →
      cliff h = (word.map (fun i => iota (B i))).prod →
      (natural h).val = (word.map reflection).prod)
    (T : H) (R : Fin c → H) (zeta : K) (hZeta : IsPrimitiveRoot zeta 8)
    (hT : cliff T = (List.ofFn (fun i => iota (B (.inl (i, true))))).prod)
    (hR : ∀ j, cliff (R j) = algebraMap K C ((zeta + zeta⁻¹)⁻¹) *
      (1 + iota (B (.inr (j, false))) * iota (B (.inr (j, true)))))
    (tNat : SO)
    (hPlus : ∀ i, tNat.val (B (.inl (i, false))) = B (.inl (i, false)))
    (hMinus : ∀ i, tNat.val (B (.inl (i, true))) = -B (.inl (i, true)))
    (hE : ∀ j, tNat.val (B (.inr (j, false))) = -B (.inr (j, true)))
    (hJ : ∀ j, tNat.val (B (.inr (j, true))) = B (.inr (j, false)))
    (pi : SO →* D) (piSC : H →* D) (hSquarePi : pi.comp natural = piSC)
    (sDual : D) (hParameter : pi tNat = sDual) :
    natural (T * (List.ofFn R).prod) = tNat ∧
    piSC (T * (List.ofFn R).prod) = sDual := by
  classical
  let Rnat : Fin c → V ≃ₗ[K] V := fun j => (natural (R j)).val
  have hRE (j : Fin c) : Rnat j (B (.inr (j, false))) = -B (.inr (j, true)) := by
    apply natural_of_intertwining iota hiota cliff SO natural hNatural (R j)
    rw [hR, map_neg]
    exact plane_left _ _ _ (hSquare _) (hSquare _) (hAnti _ _ (by simp))
  have hRJ (j : Fin c) : Rnat j (B (.inr (j, true))) = B (.inr (j, false)) := by
    apply natural_of_intertwining iota hiota cliff SO natural hNatural (R j)
    rw [hR]
    exact plane_right _ _ _ (hSquare _) (hSquare _)
  have hRother (j : Fin c) (i : Index s c)
      (hiE : i ≠ .inr (j, false)) (hiJ : i ≠ .inr (j, true)) : Rnat j (B i) = B i := by
    apply natural_of_intertwining iota hiota cliff SO natural hNatural (R j)
    rw [hR]
    exact plane_other _ _ _ _ (hAnti _ _ (Ne.symm hiE)) (hAnti _ _ (Ne.symm hiJ))
  let minusWord : List (Index s c) := List.ofFn (fun i => .inl (i, true))
  have hTEven : Even minusWord.length := by
    rw [Nat.even_iff]
    simp only [minusWord, List.length_ofFn]
    omega
  have hTword : cliff T = (minusWord.map (fun i => iota (B i))).prod := by
    simpa only [minusWord, List.map_ofFn, Function.comp_def] using hT
  have hTnat : (natural T).val = (minusWord.map reflection).prod :=
    hEvenWord minusWord T hTEven hTword
  have hTblock (i : Fin (2 * s ^ 2)) (b : Bool) :
      (natural T).val (B (.inl (i, b))) =
        (if b then -B (.inl (i, b)) else B (.inl (i, b))) := by
    rw [hTnat]
    cases b with
    | false =>
      simpa [minusWord, List.map_ofFn, Function.comp_def, List.sum_ofFn] using
        cachedReflectionWord B reflection hReflection minusWord (.inl (i, false))
    | true =>
      simpa [minusWord, List.map_ofFn, Function.comp_def, List.sum_ofFn] using
        cachedReflectionWord B reflection hReflection minusWord (.inl (i, true))
  have hTplane (j : Fin c) (b : Bool) :
      (natural T).val (B (.inr (j, b))) = B (.inr (j, b)) := by
    rw [hTnat]
    simpa [minusWord, List.map_ofFn, Function.comp_def, List.sum_ofFn] using
      cachedReflectionWord B reflection hReflection minusWord (.inr (j, b))
  have hPblock (L : List (Fin c)) (i : Fin (2 * s ^ 2)) (b : Bool) :
      (L.map Rnat).prod (B (.inl (i, b))) = B (.inl (i, b)) := by
    induction L with
    | nil => simp
    | cons j L ih =>
      simp only [List.map_cons, List.prod_cons, LinearEquiv.mul_apply, ih]
      exact hRother j (.inl (i, b)) (by simp) (by simp)
  have hPplanes (j : Fin c) :
      (List.ofFn Rnat).prod (B (.inr (j, false))) = -B (.inr (j, true)) ∧
      (List.ofFn Rnat).prod (B (.inr (j, true))) = B (.inr (j, false)) := by
    have he := ordered_planes_apply Rnat
      (fun j => B (.inr (j, false))) (fun j => B (.inr (j, true))) hRE hRJ
      (fun i j hij => hRother i (.inr (j, false)) (by simp [Ne.symm hij]) (by simp))
      (fun i j hij => hRother i (.inr (j, true)) (by simp) (by simp [Ne.symm hij]))
      (List.ofFn id) (List.nodup_ofFn.mpr Function.injective_id) j
    simpa [List.map_ofFn, Function.comp_def] using he
  have hPnat : (natural (List.ofFn R).prod).val = (List.ofFn Rnat).prod := by
    change (SO.subtype.comp natural) (List.ofFn R).prod = _
    rw [map_list_prod, List.map_ofFn]
    rfl
  have hNat : natural (T * (List.ofFn R).prod) = tNat := by
    apply Subtype.ext
    apply B.ext'
    rintro (⟨i, b⟩ | ⟨j, b⟩)
    · rw [map_mul]
      change (natural T).val ((natural (List.ofFn R).prod).val (B (.inl (i, b)))) = _
      rw [hPnat]
      have hb := hPblock (List.ofFn id) i b
      simp only [List.map_ofFn, Function.comp_id] at hb
      rw [hb, hTblock]
      cases b <;> simp [hPlus, hMinus]
    · rw [map_mul]
      change (natural T).val ((natural (List.ofFn R).prod).val (B (.inr (j, b)))) = _
      rw [hPnat]
      cases b with
      | false => rw [(hPplanes j).1, map_neg, hTplane, hE]
      | true => rw [(hPplanes j).2, hTplane, hJ]
  refine ⟨hNat, ?_⟩
  calc
    piSC (T * (List.ofFn R).prod) = pi (natural (T * (List.ofFn R).prod)) :=
      (congrArg (fun f : H →* D => f (T * (List.ofFn R).prod)) hSquarePi).symm
    _ = pi tNat := congrArg pi hNat
    _ = sDual := hParameter

section OriginalCentre
variable {K V C HPrimal N : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Ring C] [Algebra K C] [Group HPrimal] [Group N]
variable {n : ℕ} (hn : 2 ≤ n) (Q : QuadraticForm K V)
  (B : Basis (Fin n ⊕ Fin n) K V) (SO : Subgroup (V ≃ₗ[K] V))
  (cliffPrimal : HPrimal →* C) (primalCover : NaturalCoverInput n Q B SO cliffPrimal)
  (iN : N →* HPrimal) (hInjectiveN : Function.Injective iN)
  (iNZ : Subgroup.center N →* Subgroup.center HPrimal)
  (hCentreInclusion : ∀ z : Subgroup.center N, (iNZ z : HPrimal) = iN (z : N))
  (z0 omega : Subgroup.center N) (hz02 : z0 ^ 2 = 1) (hz0ne : z0 ≠ 1)
  (hPrimalScalar : cliffPrimal (iN (z0 : N)) = -1)
  (EPrimal : Basis (Fin (2*n)) K V) (hPrimalUnit : ∀ i, Q (EPrimal i) = 1)
  (hPrimalOrthogonal : ∀ i j, i ≠ j → Q (EPrimal i + EPrimal j) = 2)
  (volumeCoeff : Kˣ) (hPrimalVolume : cliffPrimal (iN (omega : N)) =
    algebraMap K C (volumeCoeff : K) * (List.ofFn (fun i => primalCover.iota (EPrimal i))).prod)
  (zeta : K) (hZeta : IsPrimitiveRoot zeta 8)

include hn primalCover hInjectiveN hCentreInclusion hz02 hz0ne hPrimalScalar
  hPrimalUnit hPrimalOrthogonal hPrimalVolume hZeta in
/-- Cancellation through the SAME finite inclusion transfers the passed
four-word calculation to exactly the centre used by the field caller. -/
theorem original_finite_centre_words :
    ∀ z : Subgroup.center N, ∃ a b : ℕ, z = z0 ^ a * omega ^ b := by
  have hwords := (OddDOriginalY0FixedCentreR67.original_four_centre_words
    (hn := hn) (Q := Q) (B := B) (SO := SO) (cliffPrimal := cliffPrimal)
    (primalCover := primalCover) (iN := iN) (hInjectiveN := hInjectiveN)
    (iNZ := iNZ) (hCentreInclusion := hCentreInclusion)
    (z0 := z0) (omega := omega) (hz02 := hz02) (hz0ne := hz0ne)
    (hPrimalScalar := hPrimalScalar) (EPrimal := EPrimal)
    (hPrimalUnit := hPrimalUnit) (hPrimalOrthogonal := hPrimalOrthogonal)
    (volumeCoeff := volumeCoeff) (hPrimalVolume := hPrimalVolume)
    (zeta := zeta) (hZeta := hZeta)).1
  have hiNZ : Function.Injective iNZ := by
    intro x y h
    apply Subtype.ext
    apply hInjectiveN
    exact (hCentreInclusion x).symm.trans
      ((congrArg Subtype.val h).trans (hCentreInclusion y))
  intro z
  obtain ⟨⟨a, b⟩, h⟩ := hwords (iNZ z)
  refine ⟨a.toNat, b.toNat, hiNZ ?_⟩
  cases a <;> cases b <;>
    simpa [OddDOriginalDiagonalQuotientR57.centreWord] using h.symm
end OriginalCentre

open IsotypicStabilizerTraceR2 OddDOriginalSubgroupProjectorTransportR65
open OddDOriginalY0GivenPairLineR66
open OddDOriginalDistinctComponentR59 OddDOriginalCuspDenominatorR59

variable {G : Type} [Group G] [Finite G]
local instance : Finite (ConjClasses G) :=
  Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective
variable (Classes : Set (ConjClasses G))
local instance : Fintype Classes := Fintype.ofFinite Classes

/-- One SAME prescribed-character field call after deriving the ordered
Spin projection and finite-centre words. The remaining original geometric,
finite-charge, selected-lift, Jordan, trace and GM inputs stay explicit. -/
theorem original_y0_ordered_spin_given_field_le
    {D A : Type*} [Group D] [Group A]
    (N : Subgroup G) [N.Normal] (chi : Irr N)
    (z0 omega : Subgroup.center N) (hz02 : z0 ^ 2 = 1) (hz0ne : z0 ≠ 1)
    (F : D →* D) (sDual : D)
    (pDual : Subgroup.centralizer ({sDual} : Set D) →* A)
    (hLang : ∀ d : pDual.ker, ∃ correction : pDual.ker,
      ((correction : Subgroup.centralizer ({sDual} : Set D)) : D)⁻¹ *
          F ((correction : Subgroup.centralizer ({sDual} : Set D)) : D) =
        ((d : Subgroup.centralizer ({sDual} : Set D)) : D))
    (k : A) (reflection : D) (cParam : ℕ)
    (hk2 : k ^ 2 = 1)
    (hs4 : sDual ^ 4 = 1) (hs2 : cParam = 0 → sDual ^ 2 = 1)
    (p : ℕ) [Fact p.Prime] (rankS : ℕ)
    {KCharge : Type*} [Field KCharge] [ExpChar KCharge p]
    (fCharge : ℕ) (zetaCharge : KCharge)
    (hPrimitiveCharge : IsPrimitiveRoot zetaCharge 8) (hOddCharge : Odd (p ^ fCharge))
    {ACharge : Type*} [Ring ACharge] [Algebra KCharge ACharge]
    {HCharge : Type} [Group HCharge]
    (cliffCharge : HCharge →* ACharge) (hFaithfulCharge : Function.Injective cliffCharge)
    (zDualCharge : Subgroup.center HCharge) (hzDualCharge : zDualCharge ^ 2 = 1)
    (hScalarCharge : cliffCharge (zDualCharge : HCharge) = -1)
    (bCharge : HCharge) (uPlusCharge uZeroCharge : ACharge)
    (hLiftCharge : cliffCharge bCharge = uPlusCharge * uZeroCharge)
    (hPlusSquareCharge : uPlusCharge * uPlusCharge = 1)
    (hZeroSquareCharge : uZeroCharge * uZeroCharge = 1)
    (hPlusZeroCharge : uPlusCharge * uZeroCharge = -(uZeroCharge * uPlusCharge))
    (scalarFCharge : HCharge →* HCharge) (PhiCharge : ACharge →+* ACharge)
    (hIntertwineCharge : ∀ h : HCharge, cliffCharge (scalarFCharge h) = PhiCharge (cliffCharge h))
    (hCoefficientsCharge : ∀ t : KCharge,
      PhiCharge (algebraMap KCharge ACharge t) =
        algebraMap KCharge ACharge (iterateFrobenius KCharge p fCharge t))
    (hFPlusCharge : PhiCharge uPlusCharge = uPlusCharge)
    (hFZeroCharge : PhiCharge uZeroCharge = uZeroCharge)
    (TCharge : HCharge) (tailCharge : List ACharge)
    (hLiteralTCharge : cliffCharge TCharge = uZeroCharge * tailCharge.prod)
    (hPlusTailCharge : ∀ v ∈ tailCharge, uPlusCharge * v = -(v * uPlusCharge))
    (hZeroTailCharge : ∀ v ∈ tailCharge, uZeroCharge * v = -(v * uZeroCharge))
    (hFTailCharge : ∀ v ∈ tailCharge, PhiCharge v = v)
    (ECharge JCharge : Fin cParam → ACharge) (planeFactorsCharge : Fin cParam → HCharge)
    (hLiteralFactorsCharge : ∀ j : Fin cParam,
      cliffCharge (planeFactorsCharge j) = algebraMap KCharge ACharge
        ((zetaCharge + zetaCharge⁻¹)⁻¹) * (1 + ECharge j * JCharge j))
    (hPlusECharge : ∀ j : Fin cParam, uPlusCharge * ECharge j = -(ECharge j * uPlusCharge))
    (hZeroECharge : ∀ j : Fin cParam, uZeroCharge * ECharge j = -(ECharge j * uZeroCharge))
    (hPlusJCharge : ∀ j : Fin cParam, uPlusCharge * JCharge j = -(JCharge j * uPlusCharge))
    (hZeroJCharge : ∀ j : Fin cParam, uZeroCharge * JCharge j = -(JCharge j * uZeroCharge))
    (hFECharge : ∀ j : Fin cParam, PhiCharge (ECharge j) = ECharge j)
    (hFJCharge : ∀ j : Fin cParam, PhiCharge (JCharge j) = JCharge j)
    (xCharge : ℕ)
    (piSCCharge : HCharge →* D)
    (hPiScalarCharge : piSCCharge (zDualCharge : HCharge) = 1)
    (FqBarCharge : D →* D)
    (hCoverSquareCharge : ∀ h : HCharge,
      piSCCharge (scalarFCharge h) = FqBarCharge (piSCCharge h))
    (hActualFCharge : F =
      ((MulAut.conj (piSCCharge bCharge)) ^ xCharge).toMonoidHom.comp
        (((MulAut.conj (piSCCharge bCharge)) ^
          ((rankS ^ 2) * (((p ^ fCharge - 1) / 2) % 2))).toMonoidHom.comp FqBarCharge))
    (MCharge : Fin (2 * rankS ^ 2) → ACharge)
    (firstCharge : Fin (2 * rankS ^ 2))
    (hZeroMCharge : uZeroCharge = MCharge firstCharge)
    (hMWordCharge : (List.ofFn MCharge).prod = uZeroCharge * tailCharge.prod)
    (hMSquareCharge : ∀ i, MCharge i * MCharge i = 1)
    (hESquareCharge : ∀ i, ECharge i * ECharge i = 1)
    (hJSquareCharge : ∀ i, JCharge i * JCharge i = 1)
    (hMMCharge : ∀ i j, i ≠ j → MCharge i * MCharge j = -(MCharge j * MCharge i))
    (hEECharge : ∀ i j, i ≠ j → ECharge i * ECharge j = -(ECharge j * ECharge i))
    (hJJCharge : ∀ i j, i ≠ j → JCharge i * JCharge j = -(JCharge j * JCharge i))
    (hEJCharge : ∀ i j, ECharge i * JCharge j = -(JCharge j * ECharge i))
    (hMECharge : ∀ i j, MCharge i * ECharge j = -(ECharge j * MCharge i))
    (hMJCharge : ∀ i j, MCharge i * JCharge j = -(JCharge j * MCharge i))
    (hPlusMCharge : ∀ i, uPlusCharge * MCharge i = -(MCharge i * uPlusCharge))
    (bPrimeCharge : HCharge)
    (hPrimeCharge : cliffCharge bPrimeCharge =
      uPlusCharge ^ (cParam % 2) * (List.ofFn JCharge).prod)
    (hReflectionCharge : reflection = piSCCharge bPrimeCharge)
    (pairCharge : Subgroup.center HCharge →* (Subgroup.center N →* ℂˣ))
    (hDualityCharge : ∀ z : Subgroup.center HCharge,
      (z : HCharge) =
        (((MulAut.conj bCharge) ^ (xCharge + (rankS ^ 2) * (((p ^ fCharge - 1) / 2) % 2))).toMonoidHom.comp scalarFCharge)
          (TCharge * (List.ofFn planeFactorsCharge).prod) * (TCharge * (List.ofFn planeFactorsCharge).prod)⁻¹ →
      chi.realization.centralCharacter = pairCharge z)
    {Dtilde : Type*} [Group Dtilde]
    (Ftilde : Dtilde →* Dtilde) (q : Dtilde →* D)
    (hfixedLift : ∀ h : D, F h = h →
      ∃ hTilde : Dtilde, Ftilde hTilde = hTilde ∧ q hTilde = h)
    (hkernelCentral : ∀ z : Dtilde, q z = 1 → ∀ t : Dtilde, Commute z t)
    (sTilde : Dtilde) (hqs : q sTilde = sDual) (hFsTilde : Ftilde sTilde = sTilde)
    (R : Subgroup Dtilde) [Finite R] (hR : ∀ x, x ∈ R ↔ Ftilde x = x)
    (hcommon : Monoid.exponent R = Monoid.exponent G)
    (T : Subgroup Dtilde) (hsT : sTilde ∈ T) (hkernelT : q.ker ≤ T)
    (isMaxSplit : Subgroup Dtilde → Prop) (hT : isMaxSplit T)
    (hTtransport : ∀ h : Dtilde, h ∈ R →
      (Subgroup.centralizer ({sTilde} : Set Dtilde)).map (MulAut.conj h).toMonoidHom =
        Subgroup.centralizer ({sTilde} : Set Dtilde) →
      isMaxSplit (T.map (MulAut.conj h).toMonoidHom))
    (hGM : ∀ T1 T2 : Subgroup Dtilde, isMaxSplit T1 → isMaxSplit T2 →
      ∃ cR : Dtilde, cR ∈ R ∧ cR ∈ Subgroup.centralizer ({sTilde} : Set Dtilde) ∧
        T1.map (MulAut.conj cR).toMonoidHom = T2)
    {LabelO LabelJ HO HJ : Type*} [Group HO] [Group HJ] [Finite HJ]
    (orthogonal : LabelO → Irr HO) (typeA : LabelJ → Irr HJ)
    (hOrthogonal : Function.Injective orthogonal) (hTypeA : Function.Injective typeA)
    (graph : LabelO → LabelO) (graphGroup : MulAut HO)
    (hGraph : ∀ v x, orthogonal (graph v) x = orthogonal v (graphGroup x))
    (dual : LabelJ → LabelJ) (hDual : ∀ j x, typeA (dual j) x = typeA j x⁻¹)
    (cusp : LabelO) (staircase : LabelJ)
    (hCuspGraph : ∀ x, orthogonal cusp (graphGroup x) = orthogonal cusp x)
    (hCuspRat : ∀ x, ∃ a : ℚ, orthogonal cusp x = (a : ℂ))
    (hStaircaseRat : ∀ x, ∃ a : ℚ, typeA staircase x = (a : ℂ))
    (coefficientO : (ℂ ≃ₐ[ℚ] ℂ) → LabelO → LabelO)
    (coefficientJ : (ℂ ≃ₐ[ℚ] ℂ) → LabelJ → LabelJ)
    (coefficientTuple : (ℂ ≃ₐ[ℚ] ℂ) → LabelO × LabelO × LabelJ → LabelO × LabelO × LabelJ)
    (hCoefficientO : ∀ t v x, orthogonal (coefficientO t v) x = t (orthogonal v x))
    (hCoefficientJ : ∀ t j x, typeA (coefficientJ t j) x = t (typeA j x))
    (hCoefficientTuple : ∀ t (v w : LabelO) (j : LabelJ),
      coefficientTuple t (v, w, j) = (coefficientO t v, coefficientO t w, coefficientJ t j))
    (transport : Dtilde → LabelO × LabelO × LabelJ → LabelO × LabelO × LabelJ)
    (hTransport : ∀ n : Dtilde, n ∈ R → n ∈ Subgroup.normalizer (T : Set Dtilde) →
      (Subgroup.centralizer ({sTilde} : Set Dtilde)).map (MulAut.conj n).toMonoidHom =
        Subgroup.centralizer ({sTilde} : Set Dtilde) →
      ∃ swap leftGraph rightGraph dualFlag : Bool, ∀ t : LabelO × LabelO × LabelJ,
        transport n t =
          (if leftGraph then graph (if swap then t.2.1 else t.1)
            else (if swap then t.2.1 else t.1),
           if rightGraph then graph (if swap then t.1 else t.2.1)
            else (if swap then t.1 else t.2.1),
           if dualFlag then dual t.2.2 else t.2.2))
    (lineEquiv : ↥(q.ker ⊓ R) ≃* (G ⧸ N →* ℂˣ))
    (character : Dtilde → LabelO × LabelO × LabelJ → Irr G)
    (hG : BrauerRealisationInput G) (hN : BrauerRealisationInput N)
    (hcomplex : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      ∃ tauCoeff : ℂ ≃ₐ[ℚ] ℂ,
        ∀ z : cyclotomicClosure, (sigma z : ℂ) = tauCoeff (z : ℂ))
    (hSV : ∀ (sigma0 : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
      (tau0 : ℂ ≃ₐ[ℚ] ℂ) (r : ℕ),
      (∀ z : cyclotomicClosure, (sigma0 z : ℂ) = tau0 (z : ℂ)) →
      Nat.Coprime r (Monoid.exponent G) →
      (∀ z : cyclotomicClosure, z ^ Monoid.exponent G = 1 → sigma0 z = z ^ r) →
      ∀ label, Irr.galoisConjugate hG sigma0 (character sTilde label) =
        character (sTilde ^ r) (coefficientTuple tau0 label))
    (hConjugation : ∀ t v n : Dtilde,
      t ∈ T → v ∈ T → t ∈ R → v ∈ R → n ∈ R →
      n ∈ Subgroup.normalizer (T : Set Dtilde) →
      Subgroup.centralizer ({t} : Set Dtilde) = Subgroup.centralizer ({sTilde} : Set Dtilde) →
      Subgroup.centralizer ({v} : Set Dtilde) = Subgroup.centralizer ({sTilde} : Set Dtilde) →
      n * t * n⁻¹ = v → ∀ label, character v (transport n label) = character t label)
    (hCentral : ∀ z : ↥(q.ker ⊓ R), ∀ label,
      character (sTilde * z) label =
        (character sTilde label).twist ((lineEquiv z).comp (QuotientGroup.mk' N)))
    (rho : Irr G) (hrho : rho = character sTilde (cusp, cusp, staircase))
    (rClass : Classes → G) (hr : ∀ cl, ConjClasses.mk (rClass cl) = cl.val)
    (Ac : Classes → Type) [∀ cl, Group (Ac cl)]
    (pc : ∀ cl, Multiplicative (evenSigns rankS) →* Ac cl)
    (Fc : ∀ cl, Ac cl →* Ac cl)
    (hc : ∀ cl, OriginalComponentInput (pc cl) (Fc cl))
    (c0 : Classes) (Drho : ℚ[X]) (Gamma : Classes → G → ℂ) (Y : Classes → ℂ)
    (hTaylor : characterInnerProduct
      (fun x => ∑ cl : Classes, (((Fc cl).eqLocus (MonoidHom.id (Ac cl))).index : ℂ) *
        star (Y cl) * Gamma cl x) rho =
          (Nat.card (Ac c0) : ℂ) / (Drho.trailingCoeff.den : ℂ))
    (hY : ∀ cl, Y cl = 1)
    (U : Classes → Subgroup G) (theta : ∀ cl, Irr (U cl))
    (ell : ∀ cl, U cl →* ℂˣ) (hTheta : ∀ cl x, theta cl x = (ell cl x : ℂ))
    (opp : Classes ≃ Classes)
    (hGGGR : ∀ cl, Gamma (opp cl) = inducedCharacterFunction (U cl) (theta cl))
    (hs : 2 ≤ rankS)
    {D1 D2 DA OG OH O1 O2 : ℚ[X]}
    {factorsG factorsH c1 c2 num den : List (ℕ × ℚ)} {hookA : ℕ}
    (hCusp1 : OriginalCuspInput rankS 1 D1 O1 c1)
    (hCusp2 : OriginalCuspInput rankS 1 D2 O2 c2)
    (hHook : OriginalHookInput DA hookA num den)
    (hg : ValidFactors factorsG) (hh : ValidFactors factorsH)
    (hOG : OG = unitProduct factorsG) (hOH : OH = unitProduct factorsH)
    (hJordan : Drho * OH = OG * D1 * D2 * DA)
    (hUN : ∀ cl, U cl ≤ N) (hchi : Irr.LiesAbove N.subtype chi rho)
    {Fq : Type} [Field Fq] [Finite Fq] [Algebra (ZMod p) Fq]
    (psi : AddChar (ZMod p) ℂ) (hpsi : psi ≠ 1)
    (dim : ℕ) (pi : N →* (Matrix (Fin dim) (Fin dim) Fq)ˣ)
    (X : Classes → Matrix (Fin dim) (Fin dim) Fq)
    (hTrace : ∀ cl (x : U cl), (ell cl x : ℂ) =
      psi (Algebra.trace (ZMod p) Fq (Matrix.trace
        (X cl * AllCharacteristicCayleyR2.cayley (2 : Fq)⁻¹ (2 : Fq)⁻¹
          ((pi ⟨x.val, hUN cl x.property⟩).val)))))
    {VDual VPrimal : Type*}
    [AddCommGroup VDual] [Module KCharge VDual] [FiniteDimensional KCharge VDual]
    [AddCommGroup VPrimal] [Module KCharge VPrimal] [FiniteDimensional KCharge VPrimal]
    (QDual : QuadraticForm KCharge VDual) (QPrimal : QuadraticForm KCharge VPrimal)
    (BDual : Basis (Fin (2 * rankS ^ 2 + cParam) ⊕ Fin (2 * rankS ^ 2 + cParam)) KCharge VDual)
    (BPrimal : Basis (Fin (2 * rankS ^ 2 + cParam) ⊕ Fin (2 * rankS ^ 2 + cParam)) KCharge VPrimal)
    (SODual : Subgroup (VDual ≃ₗ[KCharge] VDual))
    (SOPrimal : Subgroup (VPrimal ≃ₗ[KCharge] VPrimal))
    (dualCover : NaturalCoverInput (2 * rankS ^ 2 + cParam) QDual BDual SODual cliffCharge)
    (toOriginalDual : SODual →* D)
    (hNaturalDualSquare : toOriginalDual.comp dualCover.natural = piSCCharge)
    {HPrimal APrimal : Type*} [Group HPrimal] [Ring APrimal] [Algebra KCharge APrimal]
    (cliffPrimal : HPrimal →* APrimal) (hCliffPrimal : Function.Injective cliffPrimal)
    (primalCover : NaturalCoverInput (2 * rankS ^ 2 + cParam) QPrimal BPrimal SOPrimal cliffPrimal)
    (iN : N →* HPrimal) (hInjectiveN : Function.Injective iN)
    (FPrimal : HPrimal →* HPrimal)
    (hFixedPointsN : ∀ h : HPrimal, FPrimal h = h ↔ ∃ n : N, iN n = h)
    (iNZ : Subgroup.center N →* Subgroup.center HPrimal)
    (hCentreInclusion : ∀ z : Subgroup.center N, (iNZ z : HPrimal) = iN (z : N))
    (hPrimalScalar : cliffPrimal (iN (z0 : N)) = -1)
    (EPrimal : Basis (Fin (2 * (2 * rankS ^ 2 + cParam))) KCharge VPrimal)
    (hPrimalUnit : ∀ i, QPrimal (EPrimal i) = 1)
    (hPrimalOrthogonal : ∀ i j, i ≠ j → QPrimal (EPrimal i + EPrimal j) = 2)
    (volumeCoeff : KChargeˣ)
    (hPrimalVolume : cliffPrimal (iN (omega : N)) =
      algebraMap KCharge APrimal (volumeCoeff : KCharge) *
        (List.ofFn (fun i => primalCover.iota (EPrimal i))).prod)
    (scalarInclusion : Fq →+* KCharge)
    (BTrace : Basis (Fin dim) KCharge VPrimal)
    (hNaturalTrace : ∀ (n : N) (j : Fin dim), (primalCover.natural (iN n)).val (BTrace j) =
      ∑ i : Fin dim, scalarInclusion ((pi n).val i j) • BTrace i)
    (FZCharge : Subgroup.center HCharge →* Subgroup.center HCharge)
    (hCentralFrobenius : ∀ z : Subgroup.center HCharge, (FZCharge z : HCharge) =
      (((MulAut.conj bCharge) ^
        (xCharge + (rankS ^ 2) * (((p ^ fCharge - 1) / 2) % 2))).toMonoidHom.comp
          scalarFCharge) (z : HCharge))
    (rootFDual rootFPrimal : doubledWeights (2 * rankS ^ 2 + cParam) →+
      doubledWeights (2 * rankS ^ 2 + cParam))
    (hRootFDual : ∀ a : doubledWeights (2 * rankS ^ 2 + cParam),
      FZCharge (dualCover.centreEval (Multiplicative.ofAdd a)) =
        dualCover.centreEval (Multiplicative.ofAdd (rootFDual a)))
    (hRootFPrimal : ∀ b : doubledWeights (2 * rankS ^ 2 + cParam),
      FPrimal (primalCover.centreEval (Multiplicative.ofAdd b) : HPrimal) =
        (primalCover.centreEval (Multiplicative.ofAdd (rootFPrimal b)) : HPrimal))
    (hRootFAdjoint : ∀ a b : doubledWeights (2 * rankS ^ 2 + cParam),
      (∑ i, (rootFDual a).val i * b.val i) = ∑ i, a.val i * (rootFPrimal b).val i)
    (finitePair : chargeQuotient FZCharge →* (Subgroup.center N →* ℂˣ))
    (hPairDescent : pairCharge = finitePair.comp (chargeMap FZCharge))
    (hCanonicalPairing : ∀ (a b : doubledWeights (2 * rankS ^ 2 + cParam))
      (z : Subgroup.center N),
      iNZ z = primalCover.centreEval (Multiplicative.ofAdd b) →
      (finitePair (chargeMap FZCharge
          (dualCover.centreEval (Multiplicative.ofAdd a))) z : ℂ) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (((∑ i, a.val i * b.val i : ℤ) : ℂ) / 4)))
    (BNat : Basis (Index rankS cParam) KCharge VDual)
    (hNatSquare : ∀ i, dualCover.iota (BNat i) * dualCover.iota (BNat i) = 1)
    (hNatAnti : ∀ i j, i ≠ j → dualCover.iota (BNat i) * dualCover.iota (BNat j) =
      -(dualCover.iota (BNat j) * dualCover.iota (BNat i)))
    (reflectionNat : Index rankS cParam → VDual ≃ₗ[KCharge] VDual)
    (hReflectionNat : ∀ i j, reflectionNat i (BNat j) =
      ((-1 : KCharge) ^ (if i = j then 1 else 0)) • BNat j)
    (hEvenWordNat : ∀ word : List (Index rankS cParam), ∀ h : HCharge,
      Even word.length → cliffCharge h = (word.map (fun i => dualCover.iota (BNat i))).prod →
      (dualCover.natural h).val = (word.map reflectionNat).prod)
    (hMNat : ∀ i, MCharge i = dualCover.iota (BNat (.inl (i, true))))
    (hENat : ∀ j, ECharge j = dualCover.iota (BNat (.inr (j, false))))
    (hJNat : ∀ j, JCharge j = dualCover.iota (BNat (.inr (j, true))))
    (tNat : SODual)
    (hNatPlus : ∀ i, tNat.val (BNat (.inl (i, false))) = BNat (.inl (i, false)))
    (hNatMinus : ∀ i, tNat.val (BNat (.inl (i, true))) = -BNat (.inl (i, true)))
    (hNatE : ∀ j, tNat.val (BNat (.inr (j, false))) = -BNat (.inr (j, true)))
    (hNatJ : ∀ j, tNat.val (BNat (.inr (j, true))) = BNat (.inr (j, false)))
    (hNatParameter : toOriginalDual tNat = sDual) :
    chi.field ≤ cyclotomicField p := by
  have hn : 2 ≤ 2 * rankS ^ 2 + cParam := by
    have hmul := Nat.mul_le_mul hs hs
    nlinarith
  have hCentreWords := original_finite_centre_words
    (hn := hn) (Q := QPrimal) (B := BPrimal) (SO := SOPrimal)
    (cliffPrimal := cliffPrimal) (primalCover := primalCover)
    (iN := iN) (hInjectiveN := hInjectiveN) (iNZ := iNZ)
    (hCentreInclusion := hCentreInclusion) (z0 := z0) (omega := omega)
    (hz02 := hz02) (hz0ne := hz0ne) (hPrimalScalar := hPrimalScalar)
    (EPrimal := EPrimal) (hPrimalUnit := hPrimalUnit)
    (hPrimalOrthogonal := hPrimalOrthogonal) (volumeCoeff := volumeCoeff)
    (hPrimalVolume := hPrimalVolume) (zeta := zetaCharge) (hZeta := hPrimitiveCharge)
  have hTword : cliffCharge TCharge =
      (List.ofFn (fun i => dualCover.iota (BNat (.inl (i, true))))).prod := by
    calc
      cliffCharge TCharge = uZeroCharge * tailCharge.prod := hLiteralTCharge
      _ = (List.ofFn MCharge).prod := hMWordCharge.symm
      _ = (List.ofFn (fun i => dualCover.iota (BNat (.inl (i, true))))).prod :=
        congrArg (fun f => (List.ofFn f).prod) (funext hMNat)
  have hRword : ∀ j, cliffCharge (planeFactorsCharge j) =
      algebraMap KCharge ACharge ((zetaCharge + zetaCharge⁻¹)⁻¹) *
        (1 + dualCover.iota (BNat (.inr (j, false))) * dualCover.iota (BNat (.inr (j, true)))) := by
    intro j
    simpa only [hENat j, hJNat j] using hLiteralFactorsCharge j
  have hProjectionCharge := (original_ordered_spin_projection
    (s := rankS) (c := cParam) (B := BNat)
    (iota := dualCover.iota) (hiota := dualCover.iota_injective)
    (hSquare := hNatSquare) (hAnti := hNatAnti)
    (cliff := cliffCharge) (SO := SODual) (natural := dualCover.natural)
    (hNatural := dualCover.vector_action) (reflection := reflectionNat)
    (hReflection := hReflectionNat) (hEvenWord := hEvenWordNat)
    (T := TCharge) (R := planeFactorsCharge) (zeta := zetaCharge) (hZeta := hPrimitiveCharge)
    (hT := hTword) (hR := hRword) (tNat := tNat)
    (hPlus := hNatPlus) (hMinus := hNatMinus) (hE := hNatE) (hJ := hNatJ)
    (pi := toOriginalDual) (piSC := piSCCharge) (hSquarePi := hNaturalDualSquare)
    (sDual := sDual) (hParameter := hNatParameter)).2
  exact OddDOriginalY0NaturalCoverPairingR67.original_y0_natural_cover_given_field_le
    (G := G) (Classes := Classes)
    (D := D) (A := A) (N := N) (chi := chi)
    (z0 := z0) (omega := omega) (hz02 := hz02) (hz0ne := hz0ne)
    (F := F) (sDual := sDual) (pDual := pDual) (hLang := hLang)
    (k := k) (reflection := reflection) (cParam := cParam) (hk2 := hk2)
    (hs4 := hs4) (hs2 := hs2) (hCentreWords := hCentreWords) (p := p)
    (rankS := rankS) (KCharge := KCharge) (fCharge := fCharge) (zetaCharge := zetaCharge)
    (hPrimitiveCharge := hPrimitiveCharge) (hOddCharge := hOddCharge) (ACharge := ACharge) (HCharge := HCharge)
    (cliffCharge := cliffCharge) (hFaithfulCharge := hFaithfulCharge) (zDualCharge := zDualCharge) (hzDualCharge := hzDualCharge)
    (hScalarCharge := hScalarCharge) (bCharge := bCharge) (uPlusCharge := uPlusCharge) (uZeroCharge := uZeroCharge)
    (hLiftCharge := hLiftCharge) (hPlusSquareCharge := hPlusSquareCharge) (hZeroSquareCharge := hZeroSquareCharge) (hPlusZeroCharge := hPlusZeroCharge)
    (scalarFCharge := scalarFCharge) (PhiCharge := PhiCharge) (hIntertwineCharge := hIntertwineCharge) (hCoefficientsCharge := hCoefficientsCharge)
    (hFPlusCharge := hFPlusCharge) (hFZeroCharge := hFZeroCharge) (TCharge := TCharge) (tailCharge := tailCharge)
    (hLiteralTCharge := hLiteralTCharge) (hPlusTailCharge := hPlusTailCharge) (hZeroTailCharge := hZeroTailCharge) (hFTailCharge := hFTailCharge)
    (ECharge := ECharge) (JCharge := JCharge) (planeFactorsCharge := planeFactorsCharge) (hLiteralFactorsCharge := hLiteralFactorsCharge)
    (hPlusECharge := hPlusECharge) (hZeroECharge := hZeroECharge) (hPlusJCharge := hPlusJCharge) (hZeroJCharge := hZeroJCharge)
    (hFECharge := hFECharge) (hFJCharge := hFJCharge) (xCharge := xCharge) (piSCCharge := piSCCharge)
    (hPiScalarCharge := hPiScalarCharge) (FqBarCharge := FqBarCharge) (hCoverSquareCharge := hCoverSquareCharge) (hProjectionCharge := hProjectionCharge)
    (hActualFCharge := hActualFCharge) (MCharge := MCharge) (firstCharge := firstCharge) (hZeroMCharge := hZeroMCharge)
    (hMWordCharge := hMWordCharge) (hMSquareCharge := hMSquareCharge) (hESquareCharge := hESquareCharge) (hJSquareCharge := hJSquareCharge)
    (hMMCharge := hMMCharge) (hEECharge := hEECharge) (hJJCharge := hJJCharge) (hEJCharge := hEJCharge)
    (hMECharge := hMECharge) (hMJCharge := hMJCharge) (hPlusMCharge := hPlusMCharge) (bPrimeCharge := bPrimeCharge)
    (hPrimeCharge := hPrimeCharge) (hReflectionCharge := hReflectionCharge) (pairCharge := pairCharge) (hDualityCharge := hDualityCharge)
    (Dtilde := Dtilde) (Ftilde := Ftilde) (q := q) (hfixedLift := hfixedLift)
    (hkernelCentral := hkernelCentral) (sTilde := sTilde) (hqs := hqs) (hFsTilde := hFsTilde)
    (R := R) (hR := hR) (hcommon := hcommon) (T := T)
    (hsT := hsT) (hkernelT := hkernelT) (isMaxSplit := isMaxSplit) (hT := hT)
    (hTtransport := hTtransport) (hGM := hGM) (LabelO := LabelO) (LabelJ := LabelJ)
    (HO := HO) (HJ := HJ) (orthogonal := orthogonal) (typeA := typeA)
    (hOrthogonal := hOrthogonal) (hTypeA := hTypeA) (graph := graph) (graphGroup := graphGroup)
    (hGraph := hGraph) (dual := dual) (hDual := hDual) (cusp := cusp)
    (staircase := staircase) (hCuspGraph := hCuspGraph) (hCuspRat := hCuspRat) (hStaircaseRat := hStaircaseRat)
    (coefficientO := coefficientO) (coefficientJ := coefficientJ) (coefficientTuple := coefficientTuple) (hCoefficientO := hCoefficientO)
    (hCoefficientJ := hCoefficientJ) (hCoefficientTuple := hCoefficientTuple) (transport := transport) (hTransport := hTransport)
    (lineEquiv := lineEquiv) (character := character) (hG := hG) (hN := hN)
    (hcomplex := hcomplex) (hSV := hSV) (hConjugation := hConjugation) (hCentral := hCentral)
    (rho := rho) (hrho := hrho) (rClass := rClass) (hr := hr)
    (Ac := Ac) (pc := pc) (Fc := Fc) (hc := hc)
    (c0 := c0) (Drho := Drho) (Gamma := Gamma) (Y := Y)
    (hTaylor := hTaylor) (hY := hY) (U := U) (theta := theta)
    (ell := ell) (hTheta := hTheta) (opp := opp) (hGGGR := hGGGR)
    (hs := hs) (D1 := D1) (D2 := D2) (DA := DA)
    (OG := OG) (OH := OH) (O1 := O1) (O2 := O2)
    (factorsG := factorsG) (factorsH := factorsH) (c1 := c1) (c2 := c2)
    (num := num) (den := den) (hookA := hookA) (hCusp1 := hCusp1)
    (hCusp2 := hCusp2) (hHook := hHook) (hg := hg) (hh := hh)
    (hOG := hOG) (hOH := hOH) (hJordan := hJordan) (hUN := hUN)
    (hchi := hchi) (Fq := Fq) (psi := psi) (hpsi := hpsi)
    (dim := dim) (pi := pi) (X := X) (hTrace := hTrace)
    (VDual := VDual) (VPrimal := VPrimal) (QDual := QDual) (QPrimal := QPrimal)
    (BDual := BDual) (BPrimal := BPrimal) (SODual := SODual) (SOPrimal := SOPrimal)
    (dualCover := dualCover) (toOriginalDual := toOriginalDual) (hNaturalDualSquare := hNaturalDualSquare) (HPrimal := HPrimal)
    (APrimal := APrimal) (cliffPrimal := cliffPrimal) (hCliffPrimal := hCliffPrimal) (primalCover := primalCover)
    (iN := iN) (hInjectiveN := hInjectiveN) (FPrimal := FPrimal) (hFixedPointsN := hFixedPointsN)
    (iNZ := iNZ) (hCentreInclusion := hCentreInclusion) (hPrimalScalar := hPrimalScalar) (EPrimal := EPrimal)
    (hPrimalUnit := hPrimalUnit) (hPrimalOrthogonal := hPrimalOrthogonal) (volumeCoeff := volumeCoeff) (hPrimalVolume := hPrimalVolume)
    (scalarInclusion := scalarInclusion) (BTrace := BTrace) (hNaturalTrace := hNaturalTrace) (FZCharge := FZCharge)
    (hCentralFrobenius := hCentralFrobenius) (rootFDual := rootFDual) (rootFPrimal := rootFPrimal) (hRootFDual := hRootFDual)
    (hRootFPrimal := hRootFPrimal) (hRootFAdjoint := hRootFAdjoint) (finitePair := finitePair) (hPairDescent := hPairDescent)
    (hCanonicalPairing := hCanonicalPairing)

end Feit.OddDOriginalY0OrderedSpinProjectionR69
