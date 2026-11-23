import Feit.FiniteTorusCommonLevelLabelsR3
import Feit.FiniteTorusDeterminantLabelsR5
import Feit.FiniteTorusCyclotomicLabelsR6

/-! Genuine norm inflation commutes with determinant and cyclotomic actions
on the actual dual labels. This connects own-rank labels to the original
common level without a supplied action or return compatibility. -/

noncomputable section
namespace Feit.FiniteTorusCommonLevelActionsR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3 FiniteTorusDualLabelsR3
open FiniteTorusCommonLevelOrbitsR3

section Orbits
variable {T : Type*} [CommGroup T] (phi : MulAut T) (m M : ℕ)
  [Finite (fixedTorus phi m)] [Finite (fixedTorus phi M)] (hdiv : m ∣ M)

theorem orbit_cyclotomic (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (o : DualOrbits phi m ℂ) :
    inflateOrbit phi m M hdiv ℂ (FiniteTorusCyclotomicOrbitsR6.orbitMap phi m sigma o) =
      FiniteTorusCyclotomicOrbitsR6.orbitMap phi M sigma (inflateOrbit phi m M hdiv ℂ o) := by
  induction o using Quotient.inductionOn with
  | h xi =>
    simp only [inflateOrbit_mk, FiniteTorusCyclotomicOrbitsR6.orbitMap_mk,
      FiniteTorusCyclotomicOrbitsR6.galoisCharacter_inflateTo]

theorem bounded_cyclotomic
    (hnorm : Function.Surjective (ScalarTorusNormDivisorsR3.normTo phi M m hdiv))
    (n : ℕ) (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (o : BoundedDualOrbits phi m ℂ n) :
    boundedInflate phi m M hdiv ℂ hnorm n (FiniteTorusCyclotomicOrbitsR6.boundedEquiv phi m n sigma o) =
      FiniteTorusCyclotomicOrbitsR6.boundedEquiv phi M n sigma
        (boundedInflate phi m M hdiv ℂ hnorm n o) := by
  apply Subtype.ext
  exact orbit_cyclotomic phi m M hdiv sigma o.val
end Orbits

section Labels
variable (L : Type*) [Field L] [IsAlgClosed L]
  (phi : MulAut Lˣ) (Q : ℤ) (hphi : ∀ x, phi x = x ^ Q)
  (hQ : ∀ d : ℕ, 0 < d → Q ^ d ≠ 1 ∧ Q ^ d ≠ -1)
  (m M n : ℕ) (hm : 0 < m) (hM : 0 < M) (hdiv : m ∣ M)
  (hcover : ∀ d : ℕ, 0 < d → d ≤ n → d ∣ m)
  [Finite (fixedTorus phi m)] [Finite (fixedTorus phi M)]

theorem labels_twist (ell : Characters phi 1 ℂ) (lam : Labels phi m ℂ n) :
    FiniteTorusCommonLevelLabelsR3.labelsEquiv L phi Q hphi hQ m M n hm hM hdiv hcover
      (FiniteTorusDeterminantLabelsR5.labelsEquiv phi m ℂ n ell lam) =
      FiniteTorusDeterminantLabelsR5.labelsEquiv phi M ℂ n ell
        (FiniteTorusCommonLevelLabelsR3.labelsEquiv L phi Q hphi hQ m M n hm hM hdiv hcover lam) := by
  apply Subtype.ext
  funext o
  obtain ⟨x, rfl⟩ := (boundedEquiv L phi Q hphi hQ m M n hm hM hdiv hcover).surjective o
  obtain ⟨y, rfl⟩ := (FiniteTorusDeterminantOrbitsR5.boundedEquiv phi m ℂ n ell).surjective x
  rw [FiniteTorusCommonLevelLabelsR3.labelsEquiv_apply,
    FiniteTorusDeterminantLabelsR5.labelsEquiv_apply]
  have hs := FiniteTorusDeterminantOrbitsR5.boundedEquiv_inflate phi m ℂ M n hm hdiv
    (ScalarTorusNormDivisorsR3.normTo_surjective_of_power L phi Q hphi M m hM hm hdiv (hQ m hm).2) ell y
  change boundedEquiv L phi Q hphi hQ m M n hm hM hdiv hcover
    (FiniteTorusDeterminantOrbitsR5.boundedEquiv phi m ℂ n ell y) =
    FiniteTorusDeterminantOrbitsR5.boundedEquiv phi M ℂ n ell
      (boundedEquiv L phi Q hphi hQ m M n hm hM hdiv hcover y) at hs
  rw [hs, FiniteTorusDeterminantLabelsR5.labelsEquiv_apply,
    FiniteTorusCommonLevelLabelsR3.labelsEquiv_apply]

theorem labels_cyclotomic (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (lam : Labels phi m ℂ n) :
    FiniteTorusCommonLevelLabelsR3.labelsEquiv L phi Q hphi hQ m M n hm hM hdiv hcover
      (FiniteTorusCyclotomicLabelsR6.labelsEquiv phi m n sigma lam) =
      FiniteTorusCyclotomicLabelsR6.labelsEquiv phi M n sigma
        (FiniteTorusCommonLevelLabelsR3.labelsEquiv L phi Q hphi hQ m M n hm hM hdiv hcover lam) := by
  apply Subtype.ext
  funext o
  obtain ⟨x, rfl⟩ := (boundedEquiv L phi Q hphi hQ m M n hm hM hdiv hcover).surjective o
  obtain ⟨y, rfl⟩ := (FiniteTorusCyclotomicOrbitsR6.boundedEquiv phi m n sigma).surjective x
  rw [FiniteTorusCommonLevelLabelsR3.labelsEquiv_apply,
    FiniteTorusCyclotomicLabelsR6.labelsEquiv_apply]
  have hs := bounded_cyclotomic phi m M hdiv
    (ScalarTorusNormDivisorsR3.normTo_surjective_of_power L phi Q hphi M m hM hm hdiv (hQ m hm).2) n sigma y
  change boundedEquiv L phi Q hphi hQ m M n hm hM hdiv hcover
    (FiniteTorusCyclotomicOrbitsR6.boundedEquiv phi m n sigma y) =
    FiniteTorusCyclotomicOrbitsR6.boundedEquiv phi M n sigma
      (boundedEquiv L phi Q hphi hQ m M n hm hM hdiv hcover y) at hs
  rw [hs, FiniteTorusCyclotomicLabelsR6.labelsEquiv_apply,
    FiniteTorusCommonLevelLabelsR3.labelsEquiv_apply]
end Labels

end Feit.FiniteTorusCommonLevelActionsR6
