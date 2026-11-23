import Feit.E6O7OriginalBoundPairR45
import Feit.E6O7SemilinearRepresentativesR45

/-! The two literal words of the ORIGINAL regular semidirect group lie
in the actual algebraic Levi / whole-series pair stabilizer. The upper
action, positive representatives and lower fixed-point action are all the
native constructions, on the SAME selected inclusion and h/v/u. Universal
image/duality source interpretation remains explicit; this is the exact
pair-membership producer for the retained original supplement endpoint.
-/
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6O7OriginalSemilinearPairR45
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8 GroupSchemeNormTransportR12
open E6O7AlgebraicSeriesPairR45 RegularSemilinearExtensionR8
open E6O7SemilinearRepresentativesR45

variable (k : Type) [Field k]
  (G Greg : Grp (Over (Spec (CommRingCat.of k))))
  {V E X T : Type} [Group V] [Group E] [Group T]
  (rho : E →* MulAut V) [MulAction (Extension rho) X]
  (I : V →* Aut G) (positive : E → End G)
  (D : LeviImages k G (X := X)) (x : X)
  (himage : ∀ (a : Extension rho) y, (D.inclusion (a • y)).hom.hom.left.ker =
    (D.inclusion y ≫ representative k G rho I positive a).hom.hom.left.ker)
  (ireg : G ⟶ Greg) [Mono ireg.hom.hom]
  (regularPoints : V →* (base k ⟶ Greg.X))
  (projection : (base k ⟶ Greg.X) →* T) (q : (base k ⟶ G.X) →* T)
  (hq : ∀ u, projection (pointMap k ireg u) = q u)
  (hkernel : projection.ker ≤ (innerHom k Greg).ker)
  (hinner : ∀ v, (I v).hom ≫ ireg =
    ireg ≫ (innerHom k Greg (regularPoints v)).hom)
  (phi : End G) (gamma : Aut G) (w h : base k ⟶ G.X)
  (hg : pointAut k gamma h = h) (v : V)
  (hv : projection (regularPoints v) =
    q (E6O7OriginalFieldCorrectionR44.correction k G phi w h))
  (eF eG : E) (heF : positive eF = phi) (heG : positive eG = gamma.hom)
  (i0 : D.group x ⟶ G) (psiL : End (D.group x)) (gammaL : Aut (D.group x))
  (hselected : D.inclusion x = i0 ≫ (innerHom k G h).hom)
  (hL : i0 ≫ (innerEnd k G w⁻¹ * phi) = psiL ≫ i0)
  (hgammaL : i0 ≫ gamma.hom = gammaL.hom ≫ i0)
  (hpsiImage : ∀ f : D.group x ⟶ G,
    (psiL ≫ f).hom.hom.left.ker = f.hom.hom.left.ker)
  [Mono (D.inclusion x).hom.hom]
  (F : End G) (FL : End (D.group x))
  (hFL : FL ≫ D.inclusion x = D.inclusion x ≫ F)
  (hIF : ∀ v, (I v).hom ≫ F = F ≫ (I v).hom)
  (hpositiveF : ∀ e, positive e ≫ F = F ≫ positive e)
  (j : fixedPoints k F →* V)
  (c : V →* MulAut (fixedPoints k F)) (b : E →* MulAut (fixedPoints k F))
  (hj : Function.Injective j)
  (hc : ∀ v n, j (c v n) = v * j n * v⁻¹)
  (hb : ∀ e n, j (b e n) = rho e (j n))
  (hregularPoint : ∀ v n, (c v n).val = pointAut k (I v) n.val)
  (hpositivePoint : ∀ e n, (b e n).val = pointEnd k (positive e) n.val)

local notation "rep" => representative k G rho I positive
local notation "aUpper" => action j c rho b hj hc hb
local notation "repComm" => representative_commutes k G rho I positive F hIF hpositiveF
local notation "repPoint" => original_upper_point k G rho I positive F j c b hj hc hb hregularPoint hpositivePoint
local notation "aLower" => E6O7OriginalLowerActionR45.lowerAction
  k G D x rep himage F FL hFL repComm aUpper repPoint

variable {TD : Type} [Group TD] (FD : TD →* TD)
  (series : TD → Set (Irr (fixedPoints k FL)))
  (dual : MulAction.stabilizer (Extension rho) x → TD → TD)
  (hcovariance : ∀ a t chi, chi ∈ series t ↔
    Irr.automorphism (E6O7OriginalLowerActionR45.lowerAction
      k G D x (representative k G rho I positive) himage F FL hFL
      (representative_commutes k G rho I positive F hIF hpositiveF)
      (action j c rho b hj hc hb)
      (original_upper_point k G rho I positive F j c b hj hc hb hregularPoint hpositivePoint) a)
      chi ∈ series (dual a t))
  (hrational : ∀ z, FD z = z → ∀ t, series (z * t * z⁻¹) = series t)

include himage hq hkernel hinner hg hv heF heG hselected hL hgammaL
  hpsiImage hcovariance hrational in
theorem original_pair_words
    (t zF zG : TD) (hzF : FD zF = zF) (hzG : FD zG = zG)
    (hdualF : ∀ ha : (⟨v,eF⟩ : Extension rho) ∈ MulAction.stabilizer (Extension rho) x,
      dual ⟨(⟨v,eF⟩ : Extension rho), ha⟩ t = zF * t * zF⁻¹)
    (hdualG : ∀ ha : (SemidirectProduct.inr eG : Extension rho) ∈ MulAction.stabilizer (Extension rho) x,
      dual ⟨(SemidirectProduct.inr eG : Extension rho), ha⟩ t = zG * t * zG⁻¹) :
    (⟨v,eF⟩ : Extension rho) ∈ pairStabilizer x aLower (series t) ∧
      (SemidirectProduct.inr eG : Extension rho) ∈ pairStabilizer x aLower (series t) := by
  exact E6O7OriginalBoundPairR45.original_pair_words k G Greg D x rep himage
    ireg I regularPoints projection q hq hkernel hinner phi gamma w h hg v hv
    (⟨v,eF⟩ : Extension rho) (SemidirectProduct.inr eG)
    (field_word k G rho I positive v eF phi heF)
    (graph_word k G rho I positive eG gamma heG)
    i0 psiL gammaL hselected hL hgammaL hpsiImage
    F FL hFL repComm aUpper repPoint FD series dual hcovariance hrational
    t zF zG hzF hzG hdualF hdualG

end Feit.E6O7OriginalSemilinearPairR45
