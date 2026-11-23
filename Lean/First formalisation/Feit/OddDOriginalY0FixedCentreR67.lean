import Mathlib.Lean.Elab.Term
import Feit.OddDOriginalY0NaturalCoverPairingR67
import Feit.OddDOriginalEquivariantSpinEmbeddingR59

/-! The original primal centre in the y0 regular embedding.

Source draft only. The SAME natural-cover lattice, scalar, volume, finite
inclusion and Frobenius are retained. Four centre words and pointwise centre
fixedness are deductions. No rational Spin-to-adjoint surjectivity, character
stabilizer, dual-component condition or replacement regular group is used.
The cached root-lattice and natural-sign proofs are reused without replay.
-/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
open Module
namespace Feit.OddDOriginalY0FixedCentreR67
open OddDOriginalY0NaturalCoverPairingR67 OddDOriginalDiagonalQuotientR57
open OddDOriginalEquivariantSpinEmbeddingR59 CentralQuotientFixedObstruction

local macro "cachedRootEven" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY0NaturalCoverPairingR67
    `Feit.OddDOriginalY0NaturalCoverPairingR67.rootLattice_iff_sum_even)).raw⟩
local macro "cachedScalarParity" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY0NaturalCoverPairingR67
    `Feit.OddDOriginalY0NaturalCoverPairingR67.scalar_numerator_parity)).raw⟩
local macro "cachedNaturalScalar" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY0NaturalCoverPairingR67
    `Feit.OddDOriginalY0NaturalCoverPairingR67.natural_scalar_action)).raw⟩
local macro "cachedNaturalSign" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY0NaturalCoverPairingR67
    `Feit.OddDOriginalY0NaturalCoverPairingR67.natural_coordinate_sign)).raw⟩
local macro "cachedEvenSign" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY0NaturalCoverPairingR67
    `Feit.OddDOriginalY0NaturalCoverPairingR67.even_of_sign_one)).raw⟩
local macro "cachedOddSign" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY0NaturalCoverPairingR67
    `Feit.OddDOriginalY0NaturalCoverPairingR67.odd_of_sign_neg_one)).raw⟩
local macro "cachedEightNotTwo" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY0NaturalCoverPairingR67
    `Feit.OddDOriginalY0NaturalCoverPairingR67.primitive_eight_neg_one_ne_one)).raw⟩

private theorem even_numerator_image {n : ℕ} {H : Type*} [Group H]
    (hn : 2 ≤ n) (tau : Multiplicative (doubledWeights n) →* Subgroup.center H)
    (hkernel : ∀ a : doubledWeights n, tau (Multiplicative.ofAdd a) = 1 ↔
      ∃ u : Fin n → ℤ, u ∈ rootLattice n ∧ ∀ i, a.val i = 2 * u i)
    (z : Subgroup.center H) (a0 : doubledWeights n)
    (ha0 : tau (Multiplicative.ofAdd a0) = z)
    (u0 : Fin n → ℤ) (hu0 : ∀ i, a0.val i = 2 * u0 i)
    (hs0 : Odd (∑ i, u0 i)) (a : doubledWeights n)
    (ha : ∀ i, Even (a.val i)) :
    tau (Multiplicative.ofAdd a) = 1 ∨ tau (Multiplicative.ofAdd a) = z := by
  choose u hu using fun i => even_iff_exists_two_mul.mp (ha i)
  by_cases hs : Even (∑ i, u i)
  · exact Or.inl ((hkernel a).mpr ⟨u, (cachedRootEven hn u).mpr hs, hu⟩)
  · have hsu : Odd (∑ i, u i) := Int.not_even_iff_odd.mp hs
    have hd : tau (Multiplicative.ofAdd (a - a0)) = 1 := by
      apply (hkernel (a - a0)).mpr
      refine ⟨u - u0, (cachedRootEven hn (u - u0)).mpr ?_, ?_⟩
      · simpa only [Pi.sub_apply, Finset.sum_sub_distrib] using hsu.sub_odd hs0
      · intro i
        change a.val i - a0.val i = 2 * (u i - u0 i)
        rw [hu i, hu0 i]
        ring
    rw [ofAdd_sub, map_div, ha0] at hd
    exact Or.inr (div_eq_one.mp hd)

private theorem centre_words_from_numerators {n : ℕ} {H : Type*} [Group H]
    (hn : 2 ≤ n) (tau : Multiplicative (doubledWeights n) →* Subgroup.center H)
    (hsurj : ∀ z : Subgroup.center H, ∃ a : doubledWeights n,
      tau (Multiplicative.ofAdd a) = z)
    (hkernel : ∀ a : doubledWeights n, tau (Multiplicative.ofAdd a) = 1 ↔
      ∃ u : Fin n → ℤ, u ∈ rootLattice n ∧ ∀ i, a.val i = 2 * u i)
    (z w : Subgroup.center H) (hz : z ≠ 1)
    (a0 b0 : doubledWeights n)
    (ha0 : tau (Multiplicative.ofAdd a0) = z)
    (hb0 : tau (Multiplicative.ofAdd b0) = w)
    (haeven : ∀ i, Even (a0.val i)) (hbodd : ∀ i, Odd (b0.val i)) :
    Function.Surjective (centreWord z w) := by
  obtain ⟨u0, hu0, hs0⟩ := cachedScalarParity hn tau hkernel z hz a0 ha0 haeven
  let i0 : Fin n := ⟨0, by omega⟩
  intro c
  obtain ⟨a, ha⟩ := hsurj c
  by_cases he : Even (a.val i0)
  · have hae : ∀ i, Even (a.val i) := by
      intro i
      simpa only [sub_add_cancel] using (a.property i i0).add he
    rcases even_numerator_image hn tau hkernel z a0 ha0 u0 hu0 hs0 a hae with h | h
    · exact ⟨(false, false), by simpa [centreWord] using h.symm.trans ha⟩
    · exact ⟨(true, false), by simpa [centreWord] using h.symm.trans ha⟩
  · have hao : ∀ i, Odd (a.val i) := by
      intro i
      apply Int.not_even_iff_odd.mp
      intro hi
      apply he
      have hv := hi.sub (a.property i i0)
      have heq : a.val i - (a.val i - a.val i0) = a.val i0 := by ring
      rw [heq] at hv
      exact hv
    have hab : ∀ i, Even ((a - b0).val i) := by
      intro i
      exact (hao i).sub_odd (hbodd i)
    rcases even_numerator_image hn tau hkernel z a0 ha0 u0 hu0 hs0 (a - b0) hab with h | h
    · rw [ofAdd_sub, map_div, hb0] at h
      have hac := (div_eq_one.mp h).symm.trans ha
      exact ⟨(false, true), by simpa [centreWord] using hac⟩
    · rw [ofAdd_sub, map_div, hb0] at h
      have hac := (div_eq_iff_eq_mul.mp h).symm.trans ha
      exact ⟨(true, true), by simpa [centreWord] using hac⟩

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
/-- The four words use the original scalar and original normalized volume.
Natural actions separate two cosets; scalar nonidentity and cancellation
separate the words within those cosets. No order-two volume law is used. -/
theorem original_four_centre_words :
    Function.Surjective (centreWord (iNZ z0) (iNZ omega)) ∧
    iNZ z0 ≠ 1 ∧ (iNZ z0) * (iNZ z0) = 1 ∧
    iNZ omega ≠ 1 ∧ iNZ omega ≠ iNZ z0 ∧
    Nat.card (Subgroup.center HPrimal) = 4 := by
  have hz : iNZ z0 ≠ 1 := by
    intro he
    apply hz0ne
    apply Subtype.ext
    apply hInjectiveN
    calc
      iN (z0 : N) = (iNZ z0 : HPrimal) := (hCentreInclusion z0).symm
      _ = 1 := congrArg Subtype.val he
      _ = iN 1 := (map_one iN).symm
  have hzz : iNZ z0 * iNZ z0 = 1 := by
    rw [← pow_two, ← map_pow, hz02, map_one]
  have hneg : (-1 : K) ≠ 1 := cachedEightNotTwo hZeta
  have hscalar : cliffPrimal (iNZ z0 : HPrimal) = -1 := by
    rw [hCentreInclusion, hPrimalScalar]
  have haction : ∀ v, (primalCover.natural (iNZ z0 : HPrimal)).val v = (1 : K) • v := by
    simpa only [one_smul] using cachedNaturalScalar primalCover (iNZ z0 : HPrimal) hscalar
  have hvolume : ∀ v, (primalCover.natural (iNZ omega : HPrimal)).val v = (-1 : K) • v := by
    have hv := primalCover.full_frame_rule EPrimal hPrimalUnit hPrimalOrthogonal
      (iNZ omega : HPrimal) volumeCoeff (by rw [hCentreInclusion]; exact hPrimalVolume)
    simpa only [neg_one_smul] using hv
  obtain ⟨a0, ha0⟩ := primalCover.centre_surjective (iNZ z0)
  obtain ⟨b0, hb0⟩ := primalCover.centre_surjective (iNZ omega)
  have hae : ∀ i, Even (a0.val i) := fun i =>
    cachedEvenSign hneg _ (cachedNaturalSign primalCover a0 (iNZ z0) ha0 1 haction i)
  have hbo : ∀ i, Odd (b0.val i) := fun i =>
    cachedOddSign hneg _ (cachedNaturalSign primalCover b0 (iNZ omega) hb0 (-1) hvolume i)
  have hwords := centre_words_from_numerators hn primalCover.centreEval
    primalCover.centre_surjective primalCover.centre_kernel (iNZ z0) (iNZ omega)
    hz a0 b0 ha0 hb0 hae hbo
  let i0 : Fin n := ⟨0, by omega⟩
  have hw : iNZ omega ≠ 1 := by
    intro he
    obtain ⟨u, _, hu⟩ := (primalCover.centre_kernel b0).mp (hb0.trans he)
    have heven : Even (b0.val i0) := even_iff_exists_two_mul.mpr ⟨u i0, hu i0⟩
    exact (Int.not_even_iff_odd.mpr (hbo i0)) heven
  have hwz : iNZ omega ≠ iNZ z0 := by
    intro he
    have hs := cachedNaturalSign primalCover b0 (iNZ z0) (hb0.trans he) 1 haction i0
    exact (Int.not_even_iff_odd.mpr (hbo i0)) (cachedEvenSign hneg _ hs)
  exact ⟨hwords, hz, hzz, hw, hwz, centre_card_four _ _ hz hzz hw hwz hwords⟩

include hn primalCover hInjectiveN hCentreInclusion hz02 hz0ne hPrimalScalar
  hPrimalUnit hPrimalOrthogonal hPrimalVolume hZeta in
/-- The original finite inclusion fixes the generators. The four-word
deduction, rather than a character stabilizer, then fixes the entire centre
and the literal antidiagonal kernel of the SAME regular embedding. -/
theorem original_fixed_centre
    (FPrimal : HPrimal →* HPrimal)
    (hFixedPointsN : ∀ h, FPrimal h = h ↔ ∃ m : N, iN m = h)
    {TReg : Type*} [CommGroup TReg]
    (jReg : Subgroup.center HPrimal →* TReg) (FTReg : TReg →* TReg)
    (FZPrimal : Subgroup.center HPrimal →* Subgroup.center HPrimal)
    (hFZPrimal : ∀ z : Subgroup.center HPrimal, FPrimal (z : HPrimal) = (FZPrimal z : HPrimal))
    (hjFReg : ∀ z : Subgroup.center HPrimal, FTReg (jReg z) = jReg (FZPrimal z)) :
    Function.Surjective (centreWord (iNZ z0) (iNZ omega)) ∧
    Nat.card (Subgroup.center HPrimal) = 4 ∧
    (∀ z : Subgroup.center HPrimal, FPrimal (z : HPrimal) = z) ∧
    (∀ z : Subgroup.center HPrimal, FZPrimal z = z) ∧
    (∀ z : Subgroup.center HPrimal, FTReg (jReg z) = jReg z) ∧
    (∀ x ∈ diagonalKernel jReg, (FPrimal.prodMap FTReg) x = x) := by
  obtain ⟨hwords, hz, hzz, hw, hwz, hcard⟩ := original_four_centre_words
    (hn := hn) (Q := Q) (B := B) (SO := SO) (cliffPrimal := cliffPrimal)
    (primalCover := primalCover) (iN := iN) (hInjectiveN := hInjectiveN)
    (iNZ := iNZ) (hCentreInclusion := hCentreInclusion)
    (z0 := z0) (omega := omega) (hz02 := hz02) (hz0ne := hz0ne)
    (hPrimalScalar := hPrimalScalar) (EPrimal := EPrimal)
    (hPrimalUnit := hPrimalUnit) (hPrimalOrthogonal := hPrimalOrthogonal)
    (volumeCoeff := volumeCoeff) (hPrimalVolume := hPrimalVolume)
    (zeta := zeta) (hZeta := hZeta)
  have hfix : ∀ z : Subgroup.center N, FPrimal (iNZ z : HPrimal) = iNZ z := by
    intro z
    exact (hFixedPointsN _).mpr ⟨(z : N), (hCentreInclusion z).symm⟩
  have hcentre : ∀ z : Subgroup.center HPrimal, FPrimal (z : HPrimal) = z := by
    intro z
    obtain ⟨⟨a,b⟩,rfl⟩ := hwords z
    cases a <;> cases b <;> simp [centreWord, hfix]
  have hFZ : ∀ z : Subgroup.center HPrimal, FZPrimal z = z := by
    intro z
    exact Subtype.ext ((hFZPrimal z).symm.trans (hcentre z))
  have hT : ∀ z : Subgroup.center HPrimal, FTReg (jReg z) = jReg z := by
    intro z
    rw [hjFReg, hFZ]
  exact ⟨hwords, hcard, hcentre, hFZ, hT,
    diagonal_fixed jReg FPrimal FTReg (iNZ z0) (iNZ omega) hwords
      (hfix z0) (hfix omega) (hT _) (hT _)⟩
end OriginalCentre

section FixedCentre
variable {HPrimal N TReg : Type*} [Group HPrimal] [Group N] [CommGroup TReg]

/-- Literal equivariant and pointwise-fixed quotient maps have the same
representatives. Proofs of kernel stability do not change the quotient map. -/
theorem quotient_frobenius_eq
    (jReg : Subgroup.center HPrimal →* TReg)
    (FPrimal : HPrimal →* HPrimal) (FTReg : TReg →* TReg)
    (FZPrimal : Subgroup.center HPrimal →* Subgroup.center HPrimal)
    (hFZPrimal : ∀ z : Subgroup.center HPrimal, FPrimal (z : HPrimal) = (FZPrimal z : HPrimal))
    (hjFReg : ∀ z : Subgroup.center HPrimal, FTReg (jReg z) = jReg (FZPrimal z))
    (hf : ∀ x ∈ diagonalKernel jReg, (FPrimal.prodMap FTReg) x = x) :
    quotientFrobenius jReg FPrimal FTReg FZPrimal hFZPrimal hjFReg =
      quotientEndomorphism (diagonalKernel jReg) (FPrimal.prodMap FTReg) hf := by
  apply MonoidHom.ext
  intro x
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (diagonalKernel jReg) x
  rfl

end FixedCentre
end Feit.OddDOriginalY0FixedCentreR67
