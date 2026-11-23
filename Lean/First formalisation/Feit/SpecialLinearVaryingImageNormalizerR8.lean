import Feit.GroupSchemeImageNormalizerR8
import Feit.SpecialLinearSkewStrictFamilyR8

/-! Actual M-normalizers of every varying radical psi^n(U0). The full
schematic-image kernels are the previously constructed strict-family
kernels. Only the original U0 normalization is supplied; all subsequent
normalizers, their coherence and every test-scheme square are derived.
The original F(U0) target is handled by its own exact full image. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.SpecialLinearVaryingImageNormalizerR8
open AlgebraicSchemeActionR8 HomogeneousQuotientTranslationsR8
open SpecialLinearSkewStrictFamilyR8
variable (L I : Type) [Field L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime] [CharP L p] (w : I → ℤ)
variable (k : ℕ) (b : Bool) (e : Equiv.Perm I) (Y C0 : GeneralLinearGroup I L)
variable {M : Type*} [Group M]
variable (eta : M →* (base L ⟶ (SpecialLinearStrictAlgebraicR8.ambientGroup L I).X))
variable (s : M → Aut (group L I w b e 0))
variable (hs : ∀m,Normalizes L (i:=inclusion L I p w k b e Y C0 0) (eta m) (s m).hom)

private theorem full_kernel (n : ℕ) :
    (inclusion L I p w k b e Y C0 0 ≫
      (End.of (SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b e Y))^n).hom.hom.left.ker =
      (inclusion L I p w k b e Y C0 n).hom.hom.left.ker :=
  image_kernel L I p w k b e Y C0 n

def action (n : ℕ) : M →* Aut (group L I w b e n) := by
  letI := inclusion_closed L I p w k b e Y C0 n
  exact GroupSchemeImageNormalizerR8.action L
    (inclusion L I p w k b e Y C0 0) (inclusion L I p w k b e Y C0 n)
    ((End.of (SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b e Y))^n)
    (full_kernel L I p w k b e Y C0 n) eta s hs

theorem normalizes (n : ℕ) (m : M) :
    Normalizes L (i:=inclusion L I p w k b e Y C0 n)
      (eta m ≫ ((End.of (SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b e Y))^n).hom.hom)
      (action L I p w k b e Y C0 eta s hs n m).hom := by
  letI := inclusion_closed L I p w k b e Y C0 n
  exact GroupSchemeImageNormalizerR8.normalizes L
    (inclusion L I p w k b e Y C0 0) (inclusion L I p w k b e Y C0 n)
    ((End.of (SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b e Y))^n)
    (full_kernel L I p w k b e Y C0 n) eta s hs m

theorem action_zero (m : M) : action L I p w k b e Y C0 eta s hs 0 m=s m := by
  letI := inclusion_closed L I p w k b e Y C0 0
  letI := GroupSchemeImageAutomorphismR8.inclusion_mono L (inclusion L I p w k b e Y C0 0)
  have hn : Normalizes L (i:=inclusion L I p w k b e Y C0 0)
      (eta m) (action L I p w k b e Y C0 eta s hs 0 m).hom := by
    simpa only [pow_zero,End.one_def,Grp.id_hom_hom,Category.comp_id] using
      normalizes L I p w k b e Y C0 eta s hs 0 m
  apply Iso.ext
  apply (cancel_mono (inclusion L I p w k b e Y C0 0)).mp
  exact ((GroupSchemeImageNormalizerR8.normalizes_iff_square L _ _ _).mp hn).symm.trans
    ((GroupSchemeImageNormalizerR8.normalizes_iff_square L _ _ _).mp (hs m))

theorem normalizes_point (n : ℕ) (m : M)
    (T : Over (Spec (CommRingCat.of L))) (x : T ⟶ (group L I w b e n).X) :
    (x ≫ (action L I p w k b e Y C0 eta s hs n m).hom.hom.hom) ≫
      (inclusion L I p w k b e Y C0 n).hom.hom =
      (baseMap L T ≫ eta m ≫
        ((End.of (SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b e Y))^n).hom.hom) *
      (x ≫ (inclusion L I p w k b e Y C0 n).hom.hom) *
      (baseMap L T ≫ eta m ≫
        ((End.of (SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b e Y))^n).hom.hom)⁻¹ :=
  HomogeneousQuotientTranslationsR8.normalizes_point L _ _
    (normalizes L I p w k b e Y C0 eta s hs n m) T x

variable (f : ℕ) (c : Bool) (v : Equiv.Perm I)

def targetAction : M →* Aut (SpecialLinearSkewStrictWrapR8.targetGroup L I w c v) := by
  letI : IsClosedImmersion
      (SpecialLinearSkewStrictWrapR8.targetInclusion L I p w C0 f c v).hom.hom.left :=
    inclusion_closed L I p w f c v (1:GeneralLinearGroup I L) C0 1
  exact GroupSchemeImageNormalizerR8.action L
    (inclusion L I p w k b e Y C0 0)
    (SpecialLinearSkewStrictWrapR8.targetInclusion L I p w C0 f c v)
    (SpecialLinearPolynomialSchemeR8.word L I p f c v)
    (SpecialLinearSkewStrictWrapR8.target_kernel L I p w k b e Y C0 f c v) eta s hs

theorem target_normalizes (m : M) :
    Normalizes L (i:=SpecialLinearSkewStrictWrapR8.targetInclusion L I p w C0 f c v)
      (eta m ≫ (SpecialLinearPolynomialSchemeR8.word L I p f c v).hom.hom)
      (targetAction L I p w k b e Y C0 eta s hs f c v m).hom := by
  letI : IsClosedImmersion
      (SpecialLinearSkewStrictWrapR8.targetInclusion L I p w C0 f c v).hom.hom.left :=
    inclusion_closed L I p w f c v (1:GeneralLinearGroup I L) C0 1
  exact GroupSchemeImageNormalizerR8.normalizes L
    (inclusion L I p w k b e Y C0 0)
    (SpecialLinearSkewStrictWrapR8.targetInclusion L I p w C0 f c v)
    (SpecialLinearPolynomialSchemeR8.word L I p f c v)
    (SpecialLinearSkewStrictWrapR8.target_kernel L I p w k b e Y C0 f c v) eta s hs m

theorem target_normalizes_fixed
    (hfixed : ∀m,eta m ≫ (SpecialLinearPolynomialSchemeR8.word L I p f c v).hom.hom=eta m)
    (m : M) :
    Normalizes L (i:=SpecialLinearSkewStrictWrapR8.targetInclusion L I p w C0 f c v)
      (eta m) (targetAction L I p w k b e Y C0 eta s hs f c v m).hom := by
  have h := target_normalizes L I p w k b e Y C0 eta s hs f c v m
  rw [hfixed m] at h
  exact h

end Feit.SpecialLinearVaryingImageNormalizerR8
