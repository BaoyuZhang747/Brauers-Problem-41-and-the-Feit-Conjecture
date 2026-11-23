import Feit.ScalarLabelFieldCentralizerR6
import Feit.ScalarLabelInverseFieldR6
import Feit.ScalarLabelPrimeUnitActionsR7
import Feit.ScalarLabelReflectionGroupR7
import Feit.WeightCentralizerFrobeniusPowerR6

/-! Literal optional graph-field scalar and matrix actions, without a
separately invariant graph. Original affine multiplicities derive the
source-matrix equation; rational scalar commutation derives index commutation. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.ScalarLabelOptionalFieldR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open ScalarLabelAffineOrbitActionR6 WeightedAffineGraphActionsR6
open ScalarLabelPrimeUnitActionsR7 ScalarLabelReflectionGroupR7

variable (L : Type*) [Field L]

def unitAction (b : Bool) (tau : L ≃+* L) : MulAut Lˣ :=
  if b then ScalarLabelInverseFieldR6.inverseUnitAction L tau
    else ScalarLabelFieldCentralizerR6.unitAction L tau

theorem scalar_commute (phi : MulAut Lˣ) (b : Bool) (tau : L ≃+* L)
    (hcomm : Function.Commute phi (ScalarLabelFieldCentralizerR6.unitAction L tau)) :
    Function.Commute phi (unitAction L b tau) := by
  cases b with
  | false => exact hcomm
  | true =>
    intro x
    change phi ((ScalarLabelFieldCentralizerR6.unitAction L tau x)⁻¹)=
      (ScalarLabelFieldCentralizerR6.unitAction L tau (phi x))⁻¹
    rw [map_inv,hcomm]

theorem prime_mem [IsAlgClosed L] (p : ℕ) [Fact p.Prime] [CharP L p]
    (b : Bool) (k : ℕ) :
    unitAction L b (iterateFrobeniusEquiv L p k)∈linearParts L (primeAction L p) := by
  have hp : ScalarLabelFieldCentralizerR6.unitAction L (iterateFrobeniusEquiv L p k)∈
      linearParts L (primeAction L p) := by
    change Units.mapEquiv (iterateFrobeniusEquiv L p k).toMulEquiv∈linearParts L (primeAction L p)
    rw [←primeAction_power L p k]
    exact power_mem L (primeAction L p) k
  cases b with
  | false => exact hp
  | true =>
    have he : unitAction L true (iterateFrobeniusEquiv L p k)=
        MulEquiv.inv Lˣ*ScalarLabelFieldCentralizerR6.unitAction L (iterateFrobeniusEquiv L p k) := by
      apply MulEquiv.ext
      intro x
      rfl
    rw [he]
    exact (linearParts L (primeAction L p)).mul_mem (inversion_mem L (primeAction L p)) hp

variable (phi : MulAut Lˣ) (d n : ℕ) [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _
variable (lam : ScalarLabels L phi d n) (b : Bool) (tau : L ≃+* L) (c : Lˣ)
  (hc : ∀x,weight L phi d n lam (c*unitAction L b tau x)=weight L phi d n lam x)

def index : Equiv.Perm (Index L phi d n lam) :=
  indexAction L phi d n lam (unitAction L b tau) c hc

theorem index_commute
    (hphi : ∀x,weight L phi d n lam (1*phi x)=weight L phi d n lam x)
    (hfix : phi c=c)
    (hcomm : Function.Commute phi (ScalarLabelFieldCentralizerR6.unitAction L tau)) :
    Commute (index L phi d n lam b tau c hc) (indexAction L phi d n lam phi 1 hphi) := by
  apply Equiv.ext
  intro i
  have he : (index L phi d n lam b tau c hc (indexAction L phi d n lam phi 1 hphi i)).1=
      (indexAction L phi d n lam phi 1 hphi (index L phi d n lam b tau c hc i)).1 := by
    apply Subtype.ext
    change c*unitAction L b tau (1*phi (eigenvalue L phi d n lam i))=
      1*phi (c*unitAction L b tau (eigenvalue L phi d n lam i))
    rw [one_mul,one_mul,map_mul,hfix,scalar_commute L phi b tau hcomm]
  apply Sigma.ext he
  exact (Fin.heq_ext_iff (congrArg (fun x : fixedTorus phi d => weight L phi d n lam x.val) he)).mpr rfl

def corrected : MulAut (GeneralLinearGroup (Index L phi d n lam) L) :=
  WeightCentralizerFrobeniusPowerR6.ambient (Index L phi d n lam) L
    (index L phi d n lam b tau c hc) b tau

theorem source_matrix : corrected L phi d n lam b tau c hc (matrix L phi d n lam)=
    GeneralLinearGroup.scalar (Index L phi d n lam) c⁻¹*matrix L phi d n lam := by
  cases b with
  | false => exact ScalarLabelFieldCentralizerR6.corrected_source_matrix L phi d n lam tau c hc
  | true => exact ScalarLabelInverseFieldR6.corrected_source_matrix L phi d n lam tau c hc

theorem orbit_fibers (i j : Index L phi d n lam) :
    ScalarLabelOrbitWeightsR6.sourceWeights L phi d n lam (index L phi d n lam b tau c hc i)=
      ScalarLabelOrbitWeightsR6.sourceWeights L phi d n lam (index L phi d n lam b tau c hc j) ↔
        ScalarLabelOrbitWeightsR6.sourceWeights L phi d n lam i=
          ScalarLabelOrbitWeightsR6.sourceWeights L phi d n lam j :=
  ScalarLabelOrbitSemilinearR6.affine_fibers L phi d n lam (unitAction L b tau) c hc i j

end Feit.ScalarLabelOptionalFieldR7
