import Feit.E6O7OriginalParameterPairR45
import Feit.E6O7PositiveLeviImageR45

/-! Original O7 parameter words with the positive Levi-image premise
fully discharged by the retained mathlib-based dominance/reducedness
producer. The same chosen Levi, h/v, dual parameter, action and series are
retained; no universal schematic-image equation is supplied by the caller.
Precise Steinberg dominance and reduced chosen-Levi applicability remain
standard geometric source inputs. -/
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6O7PositiveParameterPairR46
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
  (hpsiDominant : IsDominant psiL.hom.hom.left)
  (hLeviReduced : IsReduced (D.group x).X.left)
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
  hpsiDominant hLeviReduced hcovariance hrational in
theorem original_parameter_pair_words
    (sourceField dualField dualGraph : TD →* TD) (g s0 : TD)
    (hconjugated : ∀ u, dualField (g * u * g⁻¹) = g * sourceField u * g⁻¹)
    (hsource : sourceField s0 = s0)
    (hgraphG : dualGraph g = g) (hgraphS : dualGraph s0 = s0)
    (hdualField : ∀ ha : (⟨v,eF⟩ : Extension rho) ∈ MulAction.stabilizer (Extension rho) x,
      ∀ u, dual ⟨(⟨v,eF⟩ : Extension rho), ha⟩ u = dualField u)
    (hdualGraph : ∀ ha : (SemidirectProduct.inr eG : Extension rho) ∈ MulAction.stabilizer (Extension rho) x,
      ∀ u, dual ⟨(SemidirectProduct.inr eG : Extension rho), ha⟩ u = dualGraph u) :
    (⟨v,eF⟩ : Extension rho) ∈ pairStabilizer x aLower (series (g * s0 * g⁻¹)) ∧
      (SemidirectProduct.inr eG : Extension rho) ∈
        pairStabilizer x aLower (series (g * s0 * g⁻¹)) := by
  letI : IsDominant psiL.hom.hom.left := hpsiDominant
  letI : IsReduced (D.group x).X.left := hLeviReduced
  have hpsiImage : ∀ f : D.group x ⟶ G,
      (psiL ≫ f).hom.hom.left.ker = f.hom.hom.left.ker :=
    E6O7PositiveLeviImageR45.positive_source_image k psiL
  have hfield : dualField (g * s0 * g⁻¹) = g * s0 * g⁻¹ := by
    rw [hconjugated, hsource]
  have hgraph : dualGraph (g * s0 * g⁻¹) = g * s0 * g⁻¹ := by
    simp only [map_mul, map_inv, hgraphG, hgraphS]
  apply E6O7OriginalSemilinearPairR45.original_pair_words
    k G Greg rho I positive D x himage ireg regularPoints projection q hq hkernel hinner
    phi gamma w h hg v hv eF eG heF heG i0 psiL gammaL hselected hL hgammaL hpsiImage
    F FL hFL hIF hpositiveF j c b hj hc hb hregularPoint hpositivePoint
    FD series dual hcovariance hrational (g * s0 * g⁻¹) 1 1 (map_one FD) (map_one FD)
  · intro ha
    simpa only [hdualField ha, one_mul, inv_one, mul_one] using hfield
  · intro ha
    simpa only [hdualGraph ha, one_mul, inv_one, mul_one] using hgraph

end Feit.E6O7PositiveParameterPairR46
