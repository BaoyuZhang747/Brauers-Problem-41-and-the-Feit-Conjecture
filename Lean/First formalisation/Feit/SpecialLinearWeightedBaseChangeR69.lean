import Feit.SpecialLinearSplitBaseChangeR7

/-! Scalar extension for the literal determinant-one equality-weight coordinate
ring. This reuses its existing all-algebra matrix representation. It constructs
an algebra equivalence and its SAME matrix diagram, not a finite-model Domain
or a group-scheme comparison. Those later compatibility checks remain separate. -/
noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearWeightedBaseChangeR69
open SpecialLinearCentralizerCoordinateR6
universe u
variable (I F L : Type u) [Fintype I] [DecidableEq I]
  [CommRing F] [CommRing L] [Algebra F L] (w : I → ℤ)

instance rationalCommRing : CommRing (SpecialRing F I w) :=
  inferInstanceAs (CommRing (GeneralLinearCentralizerCoordinateR6.CentralizerRing F I w ⧸
    SpecialLinearCentralizerCoordinateR6.determinantIdeal F I w))

abbrev BaseRing := L ⊗[F] SpecialRing F I w

instance baseCommRing : CommRing (BaseRing I F L w) :=
  Algebra.TensorProduct.instCommRing (R := F) (A := L) (B := SpecialRing F I w)

section Points
variable (A : Type u) [CommRing A] [Algebra L A] [Algebra F A] [IsScalarTower F L A]

def restrict (f : BaseRing I F L w →ₐ[L] A) : SpecialRing F I w →ₐ[F] A :=
  (AlgHom.liftEquiv F L (SpecialRing F I w) A).symm f

def homEquiv : (BaseRing I F L w →ₐ[L] A) ≃ (SpecialRing L I w →ₐ[L] A) :=
  (((AlgHom.liftEquiv F L (SpecialRing F I w) A).symm.trans
    (coordinateEquiv F I w)).trans (coordinateEquiv L I w).symm)

theorem homEquiv_points (f : BaseRing I F L w →ₐ[L] A) :
    toSpecial L I w (homEquiv I F L w A f) =
      toSpecial F I w (restrict I F L w A f) :=
  toSpecial_fromSpecial L I w _

variable (B : Type u) [CommRing B] [Algebra L B] [Algebra F B] [IsScalarTower F L B]

theorem restrict_comp (f : BaseRing I F L w →ₐ[L] A) (g : A →ₐ[L] B) :
    restrict I F L w B (g.comp f) =
      (g.restrictScalars F).comp (restrict I F L w A f) := by
  ext x
  rfl

theorem homEquiv_natural (f : BaseRing I F L w →ₐ[L] A) (g : A →ₐ[L] B) :
    homEquiv I F L w B (g.comp f) = g.comp (homEquiv I F L w A f) := by
  apply (coordinateEquiv L I w).injective
  change toSpecial L I w _ = toSpecial L I w _
  rw [homEquiv_points, toSpecial_comp, homEquiv_points, restrict_comp, toSpecial_comp]
  rfl
end Points

local notation "R" => BaseRing I F L w
local notation "S" => SpecialRing L I w

def equiv : R ≃ₐ[L] S :=
  TowerAlgHomRepresentabilityR7.equiv F L R S
    (fun A _ _ _ _ => homEquiv I F L w A)
    (fun A B _ _ _ _ _ _ _ _ f g => homEquiv_natural I F L w A B f g)

theorem homEquiv_equiv : homEquiv I F L w S (equiv I F L w).toAlgHom = AlgHom.id L S := by
  change (homEquiv I F L w S) ((homEquiv I F L w S).symm _) = _
  exact Equiv.apply_symm_apply _ _

variable (A : Type u) [CommRing A] [Algebra L A] [Algebra F A] [IsScalarTower F L A]

theorem homEquiv_precompose (f : S →ₐ[L] A) :
    homEquiv I F L w A (f.comp (equiv I F L w).toAlgHom) = f := by
  rw [homEquiv_natural, homEquiv_equiv]
  rfl

theorem points_diagram (f : S →ₐ[L] A) :
    toSpecial F I w (restrict I F L w A (f.comp (equiv I F L w).toAlgHom)) =
      toSpecial L I w f := by
  rw [← homEquiv_points, homEquiv_precompose]

end Feit.SpecialLinearWeightedBaseChangeR69
