import Feit.CarterOriginalBaseFactProposalsR14
import Feit.CarterThetaNormalizationR14

/-! The actual inversion-subgroup index and its square-field scalar.
The literal Carter product map alone suffices for counting: no inversion-list
dictionary or prescribed cardinality is a hypothesis. The old product statement
remains explicit and is not registered as a new input by this module. -/
noncomputable section
namespace Feit.CarterOriginalIndexR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (hproduct : ReducedWordProduct C)

include pin hproduct in
theorem inversion_card (w : D.W) :
    Nat.card (C.inversionU w) = Fintype.card k ^ C.coxeter.length w := by
  obtain ⟨l, hl, rfl⟩ := C.coxeter.exists_isReduced w
  obtain ⟨hmem, hbij⟩ := hproduct l hl
  apply inversion_card_of_bijective pin _ (reversedSuffixRoots C l) hmem hbij
  simp only [reversedSuffixRoots, List.length_ofFn, hl.eq]

include pin hproduct in
theorem normalization_square (z : ℚ) (hz : z ^ 2 = (Fintype.card k : ℚ))
    (w : D.W) :
    (z ^ C.coxeter.length w) ^ 2 = (Nat.card (C.inversionU w) : ℚ) := by
  calc
    _ = (z ^ 2) ^ C.coxeter.length w := by simp only [pow_two, mul_pow]
    _ = _ := by rw [hz, inversion_card C pin hproduct w, Nat.cast_pow]

theorem square_root_ne_zero (z : ℚ) (hz : z ^ 2 = (Fintype.card k : ℚ)) :
    z ≠ 0 := by
  intro hz0
  have hk : (Fintype.card k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply hk
  simpa only [hz0, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hz.symm

include pin hproduct in
theorem normalized_raw_reverse {K V V' : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [AddCommGroup V'] [Module K V] [Module K V']
    (z : ℚ) (hz : z ^ 2 = (Fintype.card k : ℚ)) (w : D.W)
    (A : V →ₗ[K] V') (B : V' →ₗ[K] V)
    (hraw : B.comp A = (Nat.card (C.inversionU w) : K)⁻¹ •
      (LinearMap.id : V →ₗ[K] V)) :
    (((z ^ C.coxeter.length w : ℚ) : K) • B).comp
      (((z ^ C.coxeter.length w : ℚ) : K) • A) = LinearMap.id := by
  apply CarterThetaNormalizationR14.reverse_cancel z (square_root_ne_zero z hz)
    (Fintype.card k : ℚ) hz.symm (C.coxeter.length w) A B
  simpa only [inversion_card C pin hproduct w, Nat.cast_pow,
    Rat.cast_pow, Rat.cast_natCast] using hraw

end Feit.CarterOriginalIndexR15
