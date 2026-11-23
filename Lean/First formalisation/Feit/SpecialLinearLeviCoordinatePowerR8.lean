import Feit.SpecialLinearCentralizerRetractionR6
import Feit.SpecialLinearPolynomialActionsR8
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Algebra.Ring.ULift

/-! The actual relative prime-power pullback on the equality-weight SL
coordinate ring fixes base coefficients. A separately constructed coefficient
twist composes it to absolute Frobenius. The existing domain theorem therefore
proves injectivity, without identifying relative and absolute Frobenius. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearLeviCoordinatePowerR8
open GeneralLinearCoordinateAlgebraR6 GeneralLinearCentralizerCoordinateR6
open SpecialLinearCentralizerCoordinateR6 SpecialLinearWeightBlocksR6
universe u v
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I] (w : I → ℤ)
local instance coordinateCommRing : CommRing (SpecialRing K I w) := inferInstance
local instance coordinateAlgebra : Algebra K (SpecialRing K I w) := inferInstance

def entry (i j : I) : SpecialRing K I w :=
  specialQuotient K I w (quotientMap K I w
    (GeneralLinearCoordinateAlgebraR6.entry K I i j))

def universal : specialCentralizer I w (SpecialRing K I w) :=
  toSpecial K I w (AlgHom.id K _)

theorem universal_entry (i j : I) :
    (universal K I w).val.val i j=entry K I w i j := by
  rw [universal,toSpecial_entry]
  rfl

theorem ringHom_ext {A : Type v} [CommRing A]
    (f g : SpecialRing K I w →+* A)
    (hc : ∀ a : K, f (algebraMap K (SpecialRing K I w) a)=
      g (algebraMap K (SpecialRing K I w) a))
    (he : ∀ i j, f (entry K I w i j)=g (entry K I w i j)) : f=g := by
  letI : Algebra K A := (f.comp (algebraMap K (SpecialRing K I w))).toAlgebra
  let f' : SpecialRing K I w →ₐ[K] A := { f with commutes' := fun _=>rfl }
  let g' : SpecialRing K I w →ₐ[K] A :=
    { g with commutes' := fun a=>(hc a).symm }
  have h : f'=g' := by
    apply (SpecialLinearCentralizerCoordinateR6.coordinateEquiv K I w).injective
    apply Subtype.ext
    apply Subtype.ext
    ext i j
    exact he i j
  exact congrArg AlgHom.toRingHom h

def coefficientTwist (s : K →+* K) : SpecialRing K I w →+* SpecialRing K I w :=
  let up : SpecialRing K I w →+* ULift.{u} (SpecialRing K I w) := ULift.ringEquiv.symm.toRingHom
  letI : Algebra K (ULift.{u} (SpecialRing K I w)) :=
    (up.comp ((algebraMap K (SpecialRing K I w)).comp s)).toAlgebra
  ULift.ringEquiv.toRingHom.comp
    (fromSpecial K I w (specialMap I w up (universal K I w))).toRingHom

theorem coefficientTwist_entry (s : K →+* K) (i j : I) :
    coefficientTwist K I w s (entry K I w i j)=entry K I w i j := by
  let up : SpecialRing K I w →+* ULift.{u} (SpecialRing K I w) := ULift.ringEquiv.symm.toRingHom
  letI : Algebra K (ULift.{u} (SpecialRing K I w)) :=
    (up.comp ((algebraMap K (SpecialRing K I w)).comp s)).toAlgebra
  have h := fromSpecial_entry K I w (specialMap I w up (universal K I w)) i j
  exact (congrArg ULift.down h).trans (universal_entry K I w i j)

theorem coefficientTwist_scalar (s : K →+* K) (a : K) :
    coefficientTwist K I w s (algebraMap K (SpecialRing K I w) a)=
      algebraMap K (SpecialRing K I w) (s a) := by
  let up : SpecialRing K I w →+* ULift.{u} (SpecialRing K I w) := ULift.ringEquiv.symm.toRingHom
  letI : Algebra K (ULift.{u} (SpecialRing K I w)) :=
    (up.comp ((algebraMap K (SpecialRing K I w)).comp s)).toAlgebra
  exact congrArg ULift.down
    ((fromSpecial K I w (specialMap I w up (universal K I w))).commutes a)

section Power
variable [IsDomain K] (p : ℕ) [Fact p.Prime] [CharP K p]

local instance coordinateCharP : CharP (SpecialRing K I w) p := by
  apply charP_of_injective_algebraMap (R:=K)
  intro x y hxy
  have h := congrArg (fromSpecial K I w (1 : specialCentralizer I w K)) hxy
  simpa only [AlgHom.commutes,Algebra.algebraMap_self,RingHom.id_apply] using h

def pullback (r : ℕ) : SpecialRing K I w →ₐ[K] SpecialRing K I w :=
  fromSpecial K I w (specialMap I w
    (iterateFrobenius (SpecialRing K I w) p r) (universal K I w))

theorem pullback_entry (r : ℕ) (i j : I) :
    pullback K I w p r (entry K I w i j)=entry K I w i j^(p^r) := by
  rw [pullback,entry,fromSpecial_entry]
  exact congrArg (fun x : SpecialRing K I w=>x^(p^r))
    (universal_entry K I w i j)

theorem coefficientTwist_pullback (r : ℕ) :
    (coefficientTwist K I w (iterateFrobenius K p r)).comp
      (pullback K I w p r).toRingHom=
        iterateFrobenius (SpecialRing K I w) p r := by
  apply ringHom_ext K I w
  · intro a
    change coefficientTwist K I w (iterateFrobenius K p r)
      (pullback K I w p r (algebraMap K (SpecialRing K I w) a))=_
    rw [AlgHom.commutes,coefficientTwist_scalar]
    exact map_pow (algebraMap K (SpecialRing K I w)) a (p^r)
  · intro i j
    change coefficientTwist K I w (iterateFrobenius K p r)
      (pullback K I w p r (entry K I w i j))=_
    rw [pullback_entry,map_pow,coefficientTwist_entry]
    rfl

theorem pullback_injective (i₀ : I) (r : ℕ) :
    Function.Injective (pullback K I w p r) := by
  letI := SpecialLinearCentralizerRetractionR6.specialRing_isDomain K I w i₀
  intro x y hxy
  apply iterateFrobenius_inj (SpecialRing K I w) p r
  have hx := RingHom.congr_fun (coefficientTwist_pullback K I w p r) x
  have hy := RingHom.congr_fun (coefficientTwist_pullback K I w p r) y
  exact hx.symm.trans ((congrArg (coefficientTwist K I w
    (iterateFrobenius K p r)) hxy).trans hy)

end Power
end Feit.SpecialLinearLeviCoordinatePowerR8
