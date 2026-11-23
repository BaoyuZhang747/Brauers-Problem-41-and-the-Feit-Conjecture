import Feit.E6O7OriginalPairWordsR45
import Feit.E6O7OriginalLowerActionR45

/-! Consume the ACTUAL lower fixed-group action in the same-h E6 pair words.
The lower action is constructed from the closed schematic image and original
upper fixed-group action; no arbitrary lower action is supplied. Both whole
series memberships use this literal action, the same h/v/u/selected inclusion,
and the same rational-series source. Published model/duality interpretation
and positive-isogeny image preservation remain explicit; no route closure
or full theorem is inferred merely from the intermediate memberships. -/
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6O7OriginalBoundPairR45
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8 GroupSchemeNormTransportR12
open E6O7AlgebraicSeriesPairR45

variable (k : Type) [Field k]
  (G Greg : Grp (Over (Spec (CommRingCat.of k))))
  {A X V T : Type} [Group A] [MulAction A X] [Group V] [Group T]
  (D : LeviImages k G (X := X)) (x : X)
  (representative : A → End G)
  (himage : ∀ a y, (D.inclusion (a • y)).hom.hom.left.ker =
    (D.inclusion y ≫ representative a).hom.hom.left.ker)
  (ireg : G ⟶ Greg) [Mono ireg.hom.hom]
  (I : V →* Aut G) (regularPoints : V →* (base k ⟶ Greg.X))
  (projection : (base k ⟶ Greg.X) →* T) (q : (base k ⟶ G.X) →* T)
  (hq : ∀ u, projection (pointMap k ireg u) = q u)
  (hkernel : projection.ker ≤ (innerHom k Greg).ker)
  (hinner : ∀ v, (I v).hom ≫ ireg =
    ireg ≫ (innerHom k Greg (regularPoints v)).hom)
  (phi : End G) (gamma : Aut G) (w h : base k ⟶ G.X)
  (hg : pointAut k gamma h = h)
  (v : V)
  (hv : projection (regularPoints v) =
    q (E6O7OriginalFieldCorrectionR44.correction k G phi w h))
  (fieldWord graphWord : A)
  (hfieldRep : representative fieldWord = (Aut.toEnd G) (I v) * phi)
  (hgraphRep : representative graphWord = gamma.hom)
  (i0 : D.group x ⟶ G) (psiL : End (D.group x)) (gammaL : Aut (D.group x))
  (hselected : D.inclusion x = i0 ≫ (innerHom k G h).hom)
  (hL : i0 ≫ (innerEnd k G w⁻¹ * phi) = psiL ≫ i0)
  (hgammaL : i0 ≫ gamma.hom = gammaL.hom ≫ i0)
  (hpsiImage : ∀ f : D.group x ⟶ G,
    (psiL ≫ f).hom.hom.left.ker = f.hom.hom.left.ker)


variable [Mono (D.inclusion x).hom.hom]
  (F : End G) (FL : End (D.group x))
  (hFL : FL ≫ D.inclusion x = D.inclusion x ≫ F)
  (hcomm : ∀ a, representative a ≫ F = F ≫ representative a)
  (upperAction : A →* MulAut (fixedPoints k F))
  (hupper : ∀ a n, (upperAction a n).val = pointEnd k (representative a) n.val)
local notation "aLower" => E6O7OriginalLowerActionR45.lowerAction
  k G D x representative himage F FL hFL hcomm upperAction hupper
variable {TD : Type} [Group TD] (FD : TD →* TD)
  (series : TD → Set (Irr (fixedPoints k FL)))
  (dual : MulAction.stabilizer A x → TD → TD)
  (hcovariance : ∀ a t chi, chi ∈ series t ↔
    Irr.automorphism (E6O7OriginalLowerActionR45.lowerAction
      k G D x representative himage F FL hFL hcomm upperAction hupper a) chi ∈ series (dual a t))
  (hrational : ∀ z, FD z = z → ∀ t, series (z * t * z⁻¹) = series t)

include himage hq hkernel hinner hg hv hfieldRep hgraphRep
  hselected hL hgammaL hpsiImage hcovariance hrational in
theorem original_pair_words
    (t zF zG : TD) (hzF : FD zF = zF) (hzG : FD zG = zG)
    (hdualF : ∀ ha : fieldWord ∈ MulAction.stabilizer A x,
      dual ⟨fieldWord, ha⟩ t = zF * t * zF⁻¹)
    (hdualG : ∀ ha : graphWord ∈ MulAction.stabilizer A x,
      dual ⟨graphWord, ha⟩ t = zG * t * zG⁻¹) :
    fieldWord ∈ pairStabilizer x aLower (series t) ∧
      graphWord ∈ pairStabilizer x aLower (series t) := by
  exact E6O7OriginalPairWordsR45.original_pair_words k G Greg D x representative himage
    ireg I regularPoints projection q hq hkernel hinner phi gamma w h hg v hv
    fieldWord graphWord hfieldRep hgraphRep i0 psiL gammaL hselected hL hgammaL hpsiImage
    FL aLower FD series dual hcovariance hrational t zF zG hzF hzG hdualF hdualG

end Feit.E6O7OriginalBoundPairR45
