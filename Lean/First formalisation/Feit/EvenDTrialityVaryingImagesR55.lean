import Feit.EvenDTrialityA1CubedImageSourceR55
import Feit.ClosedGroupSchemeFactorR8
import Feit.GroupSchemeImageNormalizerR8

/-! Actual positive varying images for the original Case1 skew comparison.
H_0 is literally U. Every subsequent H_n is the schematic image of the SAME
i followed by psi^n, chosen through the existing ED51-S9 image input.
The restrictions of psi and the normalizer actions are constructed using
the retained ideal-sheaf factorization and image-normalizer theorems.
No image, transition, normalizer or comparison outcome is supplied.
The actual reductive/parabolic interpretation, product quotients, loci,
ordinary DL identification and BDR series comparison remain INTERNAL. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDTrialityVaryingImagesR55
open EvenDTrialityA1CubedImageSourceR55
open AlgebraicSchemeActionR8 HomogeneousQuotientTranslationsR8

/-- Primitive SAME group, radical inclusion and corrected positive endomorphism. -/
structure Data (k : Type) [Field k] where
  U : Grp (Over (Spec (CommRingCat.of k)))
  G : Grp (Over (Spec (CommRingCat.of k)))
  i : U ⟶ G
  psi : End G
  hi : IsClosedImmersion i.hom.hom.left
  hft : LocallyOfFiniteType G.X.hom
  hqc : QuasiCompact G.X.hom
  haff : IsAffine G.X.left
  hImage : AffineImageStatement k

variable {k : Type} [Field k]

/-- The zero image is U itself; positive images use one fixed choice per n. -/
def image (D : Data k) : (n : ℕ) → ImageFactor k (D.i ≫ D.psi ^ n)
  | 0 => {
      J := D.U
      step := 𝟙 D.U
      j := D.i
      closed := D.hi
      factorization := by simp
      coordinate_injective := by intro x y h; simpa using h }
  | n + 1 => chosenImage k D.i (D.i ≫ D.psi ^ (n + 1))
      D.hi D.hft D.hqc D.haff D.hImage

theorem image_zero (D : Data k) : (image D 0).j = D.i := rfl

/-- Coordinate injectivity gives the SAME next image ideal after psi. -/
theorem transition_kernel (D : Data k) (n : ℕ) :
    ((image D n).j ≫ D.psi).hom.hom.left.ker =
      (image D (n + 1)).j.hom.hom.left.ker := by
  letI := D.haff
  have he : (image D n).step ≫ ((image D n).j ≫ D.psi) =
      D.i ≫ D.psi ^ (n + 1) := by
    rw [← Category.assoc, ← (image D n).factorization]
    simp only [pow_succ', End.mul_def, Category.assoc]
  have hs : (image D n).step.hom.hom.left ≫
      ((image D n).j ≫ D.psi).hom.hom.left =
      (D.i ≫ D.psi ^ (n + 1)).hom.hom.left :=
    congrArg (fun f => f.hom.hom.left) he
  calc
    ((image D n).j ≫ D.psi).hom.hom.left.ker =
        ((image D n).step.hom.hom.left ≫
          ((image D n).j ≫ D.psi).hom.hom.left).ker :=
      (AffineSchemeInjectiveImageR8.ker_comp_of_appTop_injective
        (image D n).step.hom.hom.left ((image D n).j ≫ D.psi).hom.hom.left
        (image D n).coordinate_injective).symm
    _ = (D.i ≫ D.psi ^ (n + 1)).hom.hom.left.ker := congrArg Scheme.Hom.ker hs
    _ = (image D (n + 1)).j.hom.hom.left.ker := (image D (n + 1)).kernel D.haff

/-- The actual positive restriction, obtained through the next closed image. -/
def transition (D : Data k) (n : ℕ) : (image D n).J ⟶ (image D (n + 1)).J :=
  ClosedGroupSchemeFactorR8.lift k (image D (n + 1)).j
    ((image D n).j ≫ D.psi) (image D (n + 1)).closed
    (transition_kernel D n).symm.le

theorem transition_square (D : Data k) (n : ℕ) :
    (image D n).j ≫ D.psi = transition D n ≫ (image D (n + 1)).j :=
  (ClosedGroupSchemeFactorR8.lift_fac k (image D (n + 1)).j
    ((image D n).j ≫ D.psi) (image D (n + 1)).closed
    (transition_kernel D n).symm.le).symm

/-- At the actual period, the target remains F(U), not an assumed U. -/
theorem target_square (D : Data k) (period : ℕ) (F : End D.G)
    (hpower : D.psi ^ period = F) :
    D.i ≫ F = (image D period).step ≫ (image D period).j := by
  rw [← hpower]
  exact (image D period).factorization

variable (D : Data k) {M : Type} [Group M]
  (eta : M →* (base k ⟶ D.G.X)) (s : M → Aut D.U)
  (hs : ∀ m, Normalizes k (i := D.i) (eta m) (s m).hom)

/-- Only the original U-normalization is supplied; every image action is derived. -/
def normalizer (n : ℕ) : M →* Aut (image D n).J := by
  letI := (image D n).closed
  exact GroupSchemeImageNormalizerR8.action k D.i (image D n).j (D.psi ^ n)
    ((image D n).kernel D.haff) eta s hs

theorem normalizes (n : ℕ) (m : M) :
    Normalizes k (i := (image D n).j) (eta m ≫ (D.psi ^ n).hom.hom)
      (normalizer D eta s hs n m).hom := by
  letI := (image D n).closed
  exact GroupSchemeImageNormalizerR8.normalizes k D.i (image D n).j (D.psi ^ n)
    ((image D n).kernel D.haff) eta s hs m

theorem target_normalizes_fixed (period : ℕ) (F : End D.G)
    (hpower : D.psi ^ period = F) (hfixed : ∀ m, eta m ≫ F.hom.hom = eta m)
    (m : M) : Normalizes k (i := (image D period).j) (eta m)
      (normalizer D eta s hs period m).hom := by
  have h := normalizes D eta s hs period m
  have hpoint : eta m ≫ (D.psi ^ period).hom.hom = eta m :=
    (congrArg (fun f : End D.G => eta m ≫ f.hom.hom) hpower).trans (hfixed m)
  simpa only [hpoint] using h

end Feit.EvenDTrialityVaryingImagesR55
