import Feit.CompactSupportIsomorphismR8

/-! A small record of actual equivariant geometry inputs. Its Euler conclusion
is derived from the fixed published compact-support clauses; no Euler equality
is stored as a field or assumed. Concrete callers retain equality to their
constructed record when controlling reduction with an opaque package. -/
noncomputable section
open CategoryTheory
namespace Feit.CompactSupportEquivariantContextR9
open ClassicalCompactSupportInterfaceR8

structure Input (K : Type) [Field K] (A : Type) [Group A] where
  source : Geometry K
  target : Geometry K
  reduction : source.obj ≅ target.obj
  sourceAction : A →* Aut source.obj
  targetAction : A →* Aut target.obj
  square : ∀ g, (sourceAction g).hom ≫ reduction.hom=
    reduction.hom ≫ (targetAction g).hom

variable {K : Type} [Field K] {p : ℕ} {A : Type} [Group A]

def Result (C : PublishedCompactSupport K p) (ell : CoefficientPrime p)
    (D : Input K A) : Prop :=
  ∀ g, eulerTrace C D.source ell D.sourceAction g=
    eulerTrace C D.target ell D.targetAction g

theorem comparison [IsAlgClosed K] [CharP K p] (hp : p.Prime)
    (C : PublishedCompactSupport K p) (hSupport : SupportInput C)
    (hIso : IsomorphismTransportInput C) (ell : CoefficientPrime p)
    (D : Input K A) : Result C ell D := by
  intro g
  apply CompactSupportIsomorphismR8.eulerTrace_isomorphism hp C hSupport hIso
    D.source D.target ell D.reduction D.sourceAction D.targetAction (MonoidHom.id A)
    ?_ g
  intro y
  apply Aut.ext
  change D.reduction.inv ≫ (D.sourceAction y).hom ≫ D.reduction.hom=
    (D.targetAction y).hom
  rw [D.square,←Category.assoc,D.reduction.inv_hom_id,Category.id_comp]

end Feit.CompactSupportEquivariantContextR9
