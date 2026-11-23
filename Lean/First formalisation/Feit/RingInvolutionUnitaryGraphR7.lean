import Feit.RingInvolutionUnitaryTransportR7

/-! On the actual Gram group for a ring automorphism, its coefficient action
is literally inverse transpose. This holds over arbitrary commutative rings,
including nonreduced rings, and retains the determinant-one and map squares. -/

noncomputable section
namespace Feit.RingInvolutionUnitaryGraphR7
open Matrix RingInvolutionUnitaryTransportR7
open GeneralLinearCorrectedGraphR6 (inverseTranspose)

variable (I : Type*) [Fintype I] [DecidableEq I]
  (A : Type*) [CommRing A] (sigma : A ≃+* A)

def coefficientAction : MulAut (unitary I A sigma) :=
  equiv I A sigma A sigma sigma (fun _ => rfl)

def specialAction : MulAut (special I A sigma) :=
  specialEquiv I A sigma A sigma sigma (fun _ => rfl)

theorem coefficient_toGL (g : unitary I A sigma) :
    (coefficientAction I A sigma g).val=GeneralLinearGroup.map sigma.toRingHom g.val := rfl

theorem coefficient_toGraph (g : unitary I A sigma) :
    (coefficientAction I A sigma g).val=inverseTranspose I A g.val := by
  have hg : inverseTranspose I A (GeneralLinearGroup.map sigma.toRingHom g.val)=g.val :=
    g.property
  have hh := congrArg (inverseTranspose I A) hg
  exact ((inverseTranspose I A).left_inv _).symm.trans hh

theorem special_toGL (g : special I A sigma) :
    (specialAction I A sigma g).val.val=GeneralLinearGroup.map sigma.toRingHom g.val.val := rfl

theorem special_toGraph (g : special I A sigma) :
    (specialAction I A sigma g).val.val=inverseTranspose I A g.val.val :=
  coefficient_toGraph I A sigma g.val

theorem coefficient_twice (g : unitary I A sigma) :
    coefficientAction I A sigma (coefficientAction I A sigma g)=g := by
  apply Subtype.ext
  rw [coefficient_toGraph,coefficient_toGraph]
  exact (inverseTranspose I A).left_inv _

theorem special_twice (g : special I A sigma) :
    specialAction I A sigma (specialAction I A sigma g)=g := by
  apply Subtype.ext
  exact coefficient_twice I A sigma g.val

variable (B : Type*) [CommRing B] (tau : B ≃+* B)
  (f : A →+* B) (hf : ∀a,f (sigma a)=tau (f a))

theorem coefficient_natural (g : unitary I A sigma) :
    map I A sigma B tau f hf (coefficientAction I A sigma g)=
      coefficientAction I B tau (map I A sigma B tau f hf g) := by
  apply Subtype.ext
  apply Units.ext
  ext i j
  exact hf (g.val.val i j)

theorem special_natural (g : special I A sigma) :
    specialMap I A sigma B tau f hf (specialAction I A sigma g)=
      specialAction I B tau (specialMap I A sigma B tau f hf g) := by
  apply Subtype.ext
  exact coefficient_natural I A sigma B tau f hf g.val

end Feit.RingInvolutionUnitaryGraphR7