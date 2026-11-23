import Feit.ImportedAlgebraicGeometryIdealSheafSubschemeR6

/-! For actual affine targets, an injective global-section pullback preserves
the kernel ideal sheaf after composition. This is a schematic statement,
independent of surjectivity on test-algebra points. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Feit.AffineSchemeInjectiveImageR8
universe u

theorem spec_appTop_injective {R S : CommRingCat.{u}} (f : R ⟶ S)
    (hf : Function.Injective f) : Function.Injective (Spec.map f).appTop := by
  intro x y hxy
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).hom).1
  apply hf
  have hx := congrArg (fun g : Scheme.Γ.obj (Opposite.op (Spec R)) ⟶ S => g x)
    (Scheme.ΓSpecIso_naturality f)
  have hy := congrArg (fun g : Scheme.Γ.obj (Opposite.op (Spec R)) ⟶ S => g y)
    (Scheme.ΓSpecIso_naturality f)
  exact hx.symm.trans ((congrArg (Scheme.ΓSpecIso S).hom hxy).trans hy)

theorem ker_comp_of_appTop_injective {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsAffine Z] (hf : Function.Injective f.appTop) : (f ≫ g).ker=g.ker := by
  rw [Scheme.ker_of_isAffine,Scheme.ker_of_isAffine]
  congr 1
  change RingHom.ker (f.appTop.hom.comp g.appTop.hom)=RingHom.ker g.appTop.hom
  exact RingHom.ker_comp_of_injective g.appTop.hom hf

theorem ker_eq_bot_of_appTop_injective {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsAffine Y] (hf : Function.Injective f.appTop) : f.ker=⊥ := by
  simpa only [Category.comp_id,Scheme.Hom.ker_eq_bot_of_isIso] using
    ker_comp_of_appTop_injective f (𝟙 Y) hf

end Feit.AffineSchemeInjectiveImageR8
