import Feit.SpecialLinearTriangularFactorizationR7
import Mathlib.GroupTheory.SemidirectProduct

/-! The strict/diagonal factorization carries the actual conjugation
semidirect group law, naturally over all coefficient rings. This does not
replace the independent geometric unipotent-radical maximality theorem. -/

noncomputable section
namespace Feit.SpecialLinearTriangularSemidirectR7
open SpecialLinearWeightedTriangularR6 SpecialLinearWeightBlocksR6
open SpecialLinearStrictEntriesR6 SpecialLinearTriangularFactorizationR7

variable (I : Type*) [Fintype I] [DecidableEq I] (w : I → ℤ)
  (A : Type*) [CommRing A]

def action : specialCentralizer I w A →* MulAut (strictKernel I w A) :=
  MulAut.conjNormal.comp (inclusion I w A)

theorem action_val (c : specialCentralizer I w A) (u : strictKernel I w A) :
    (action I w A c u).val=inclusion I w A c * u.val * (inclusion I w A c)⁻¹ := rfl

def multiplication : SemidirectProduct (strictKernel I w A) (specialCentralizer I w A) (action I w A) →* specialTriangularGroup I w A :=
  SemidirectProduct.lift (strictKernel I w A).subtype (inclusion I w A) (fun c => by
    apply MonoidHom.ext
    intro u
    rfl)

def equiv : SemidirectProduct (strictKernel I w A) (specialCentralizer I w A) (action I w A) ≃* specialTriangularGroup I w A :=
  { SemidirectProduct.equivProd.trans (factorEquiv I w A) with
    map_mul' := fun x y => (multiplication I w A).map_mul x y }

theorem equiv_apply (x : SemidirectProduct (strictKernel I w A) (specialCentralizer I w A) (action I w A)) :
    equiv I w A x=x.left.val * inclusion I w A x.right := rfl

theorem equiv_inl (u : strictKernel I w A) :
    equiv I w A (SemidirectProduct.inl u)=u.val := by
  change multiplication I w A (SemidirectProduct.inl u)=_
  exact SemidirectProduct.lift_inl _ _ _ u

theorem equiv_inr (c : specialCentralizer I w A) :
    equiv I w A (SemidirectProduct.inr c)=inclusion I w A c := by
  change multiplication I w A (SemidirectProduct.inr c)=_
  exact SemidirectProduct.lift_inr _ _ _ c

variable {A} {B : Type*} [CommRing B]

theorem action_natural (f : A →+* B) (c : specialCentralizer I w A) :
    (kernelMap I w f).comp (action I w A c).toMonoidHom=
      (action I w B (SpecialLinearWeightBlocksR6.specialMap I w f c)).toMonoidHom.comp
        (kernelMap I w f) := by
  apply MonoidHom.ext
  intro u
  apply Subtype.ext
  change SpecialLinearWeightedTriangularR6.specialMap I w f
    (inclusion I w A c * u.val * (inclusion I w A c)⁻¹)=_
  rw [map_mul,map_mul,map_inv,inclusion_natural]
  rfl

def map (f : A →+* B) : SemidirectProduct (strictKernel I w A) (specialCentralizer I w A) (action I w A) →* SemidirectProduct (strictKernel I w B) (specialCentralizer I w B) (action I w B) :=
  SemidirectProduct.map (kernelMap I w f) (SpecialLinearWeightBlocksR6.specialMap I w f)
    (action_natural I w f)

theorem equiv_natural (f : A →+* B) (x : SemidirectProduct (strictKernel I w A) (specialCentralizer I w A) (action I w A)) :
    SpecialLinearWeightedTriangularR6.specialMap I w f (equiv I w A x)=
      equiv I w B (map I w f x) :=
  factorEquiv_natural I w f (x.left,x.right)

end Feit.SpecialLinearTriangularSemidirectR7
