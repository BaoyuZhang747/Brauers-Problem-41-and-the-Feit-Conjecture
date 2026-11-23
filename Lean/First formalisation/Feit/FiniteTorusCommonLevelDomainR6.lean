import Feit.FiniteTorusCommonLevelLabelsR3
import Feit.FiniteTorusDomainLabelsR6

/-! Genuine norm inflation commutes with inverse domain pullback on the
actual torus characters, orbits and labels. This supplies the own-rank to
common-level comparison without a character-covariance premise. -/

noncomputable section
namespace Feit.FiniteTorusCommonLevelDomainR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3 FiniteTorusDualLabelsR3
open FiniteTorusCommonLevelOrbitsR3 FiniteTorusDomainActionR6
open PermutationSquareOrbitEquivR6

section Orbits
variable {T : Type*} [CommGroup T] (phi a : MulAut T) (hc : Commute phi a)
  (m M : ℕ) (hdiv : m ∣ M)

theorem orbit_domain (o : DualOrbits phi m ℂ) :
    inflateOrbit phi m M hdiv ℂ
      (orbitMap (characterFrobenius phi m ℂ).toEquiv (characterEquiv phi a hc ℂ m)
        (characterEquiv_commute phi a hc ℂ m) o) =
    orbitMap (characterFrobenius phi M ℂ).toEquiv (characterEquiv phi a hc ℂ M)
      (characterEquiv_commute phi a hc ℂ M) (inflateOrbit phi m M hdiv ℂ o) := by
  induction o using Quotient.inductionOn with
  | h xi =>
    change Quotient.mk _ (ScalarTorusNormDivisorsR3.inflateTo phi M m hdiv
      (characterEquiv phi a hc ℂ m xi)) =
      Quotient.mk _ (characterEquiv phi a hc ℂ M
        (ScalarTorusNormDivisorsR3.inflateTo phi M m hdiv xi))
    rw [characterEquiv_inflateTo]

theorem bounded_domain
    (hnorm : Function.Surjective (ScalarTorusNormDivisorsR3.normTo phi M m hdiv))
    (n : ℕ) (o : BoundedDualOrbits phi m ℂ n) :
    boundedInflate phi m M hdiv ℂ hnorm n (dualEquiv phi a hc ℂ m n o) =
      dualEquiv phi a hc ℂ M n (boundedInflate phi m M hdiv ℂ hnorm n o) := by
  apply Subtype.ext
  exact orbit_domain phi a hc m M hdiv o.val
end Orbits

variable (L : Type*) [Field L] [IsAlgClosed L]
  (phi a : MulAut Lˣ) (hc : Commute phi a)
  (Q : ℤ) (hphi : ∀x,phi x=x^Q)
  (hQ : ∀d:ℕ,0<d → Q^d≠1 ∧ Q^d≠-1)
  (m M n : ℕ) (hm : 0<m) (hM : 0<M) (hdiv : m∣M)
  (hcover : ∀d:ℕ,0<d → d≤n → d∣m)
  [Finite (fixedTorus phi m)] [Finite (fixedTorus phi M)]

theorem labels_domain (lam : Labels phi m ℂ n) :
    FiniteTorusCommonLevelLabelsR3.labelsEquiv L phi Q hphi hQ m M n hm hM hdiv hcover
      (FiniteTorusDomainLabelsR6.labelsEquiv phi a hc m n lam) =
    FiniteTorusDomainLabelsR6.labelsEquiv phi a hc M n
      (FiniteTorusCommonLevelLabelsR3.labelsEquiv L phi Q hphi hQ m M n hm hM hdiv hcover lam) := by
  apply Subtype.ext
  funext o
  obtain ⟨x,rfl⟩ := (boundedEquiv L phi Q hphi hQ m M n hm hM hdiv hcover).surjective o
  obtain ⟨y,rfl⟩ := (dualEquiv phi a hc ℂ m n).surjective x
  rw [FiniteTorusCommonLevelLabelsR3.labelsEquiv_apply,FiniteTorusDomainLabelsR6.labelsEquiv_apply]
  have hs := bounded_domain phi a hc m M hdiv
    (ScalarTorusNormDivisorsR3.normTo_surjective_of_power L phi Q hphi M m hM hm hdiv (hQ m hm).2) n y
  change boundedEquiv L phi Q hphi hQ m M n hm hM hdiv hcover (dualEquiv phi a hc ℂ m n y) =
    dualEquiv phi a hc ℂ M n (boundedEquiv L phi Q hphi hQ m M n hm hM hdiv hcover y) at hs
  rw [hs,FiniteTorusDomainLabelsR6.labelsEquiv_apply,FiniteTorusCommonLevelLabelsR3.labelsEquiv_apply]

end Feit.FiniteTorusCommonLevelDomainR6
