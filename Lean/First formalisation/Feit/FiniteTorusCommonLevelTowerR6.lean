import Feit.FiniteTorusCommonLevelLabelsR3
import Feit.ScalarTorusNormDivisorTowerR3

/-! Exact composition of the actual norm-inflation orbit and label maps.
The tower laws are derived from the existing literal torus norm tower,
with all bounded carriers and finite labels retained. -/

noncomputable section
namespace Feit.FiniteTorusCommonLevelTowerR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3 FiniteTorusDualLabelsR3
open FiniteTorusCommonLevelOrbitsR3 FiniteTorusCommonLevelLabelsR3

section General
variable {T : Type*} [CommGroup T] (phi : MulAut T) (d m M : ℕ)
  (hd : 0<d) (hm : 0<m) (hdm : d∣m) (hmM : m∣M)
  (R : Type*) [CommRing R]

include hd hm in
theorem inflateOrbit_tower (o : DualOrbits phi d R) :
    inflateOrbit phi m M hmM R (inflateOrbit phi d m hdm R o) =
      inflateOrbit phi d M (hdm.trans hmM) R o := by
  induction o using Quotient.inductionOn with
  | h xi =>
    simp only [inflateOrbit_mk]
    rw [ScalarTorusNormDivisorTowerR3.inflateTo_tower phi M m d hd hm hdm hmM]
end General

variable (L : Type*) [Field L] [IsAlgClosed L]
  (phi : MulAut Lˣ) (Q : ℤ) (hphi : ∀x,phi x=x^Q)
  (hQ : ∀r:ℕ,0<r → Q^r≠1 ∧ Q^r≠-1)
  (d m M n : ℕ) (hd : 0<d) (hm : 0<m) (hM : 0<M)
  (hdm : d∣m) (hmM : m∣M)
  (hcover : ∀r:ℕ,0<r → r≤n → r∣d)

theorem boundedEquiv_tower (o : BoundedDualOrbits phi d ℂ n) :
    boundedEquiv L phi Q hphi hQ m M n hm hM hmM
      (fun r hr hrn => (hcover r hr hrn).trans hdm)
      (boundedEquiv L phi Q hphi hQ d m n hd hm hdm hcover o) =
    boundedEquiv L phi Q hphi hQ d M n hd hM (hdm.trans hmM) hcover o := by
  apply Subtype.ext
  exact inflateOrbit_tower phi d m M hd hm hdm hmM ℂ o.val

variable [Finite (fixedTorus phi d)] [Finite (fixedTorus phi m)] [Finite (fixedTorus phi M)]

theorem labelsEquiv_tower (lam : Labels phi d ℂ n) :
    labelsEquiv L phi Q hphi hQ m M n hm hM hmM
      (fun r hr hrn => (hcover r hr hrn).trans hdm)
      (labelsEquiv L phi Q hphi hQ d m n hd hm hdm hcover lam) =
    labelsEquiv L phi Q hphi hQ d M n hd hM (hdm.trans hmM) hcover lam := by
  apply Subtype.ext
  funext o
  obtain ⟨a,rfl⟩ := (boundedEquiv L phi Q hphi hQ d M n hd hM
    (hdm.trans hmM) hcover).surjective o
  rw [← boundedEquiv_tower L phi Q hphi hQ d m M n hd hm hM hdm hmM hcover]
  rw [labelsEquiv_apply,labelsEquiv_apply,boundedEquiv_tower,labelsEquiv_apply]

end Feit.FiniteTorusCommonLevelTowerR6
