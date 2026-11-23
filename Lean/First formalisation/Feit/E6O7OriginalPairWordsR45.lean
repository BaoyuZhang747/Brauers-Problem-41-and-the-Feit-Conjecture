import Feit.E6O7AlgebraicSeriesPairR45
import Feit.E6O7SameWitnessLeviTransportR44

/-! Original E6 positive-fixed-torus words in the algebraic Levi/series pair.
The selected inclusion is literally the pretransport inclusion followed by
Int(h), with the SAME h and regular lift used by the native scheme bridge.
Pretransport Levi squares, not posttransport pair memberships, are inputs.
The field and graph words first stabilize the actual closed schematic image;
universal rational-series covariance and the actual dual rational-conjugacy
equations then put BOTH words in the whole-series pair stabilizer.

The image-label/positive-representative interpretation, actual lower action,
same transported duality and positive-isogeny schematic dominance remain
precise source obligations. In particular the latter is retained explicitly;
we do not infer schematic-image equality from finite-point equality. The
pair is the larger P; neither word is assumed to fix the original chi.
-/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6O7OriginalPairWordsR45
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

include himage hq hkernel hinner hg hv hfieldRep hgraphRep
  hselected hL hgammaL hpsiImage in
theorem original_levi_words :
    fieldWord ∈ MulAction.stabilizer A x ∧ graphWord ∈ MulAction.stabilizer A x := by
  have hf := E6O7RegularLiftSchemeActionR44.actual_positive_field_scheme
    k G Greg ireg I regularPoints projection q hq hkernel hinner phi w h v hv
  have hfieldSquare : D.inclusion x ≫ representative fieldWord = psiL ≫ D.inclusion x := by
    rw [hfieldRep, hf, hselected]
    exact E6O7SameWitnessLeviTransportR44.levi_frobenius_square
      k i0 (innerEnd k G w⁻¹ * phi) psiL hL h
  have hgraphSquare : D.inclusion x ≫ representative graphWord =
      gammaL.hom ≫ D.inclusion x := by
    rw [hgraphRep, hselected]
    exact E6O7SameWitnessLeviTransportR44.subgroup_graph_square
      k i0 gamma gammaL hgammaL h hg
  exact ⟨levi_mem_of_square k G D representative himage x fieldWord psiL
      hfieldSquare (hpsiImage (D.inclusion x)),
    levi_mem_of_automorphism_square k G D representative himage x graphWord gammaL
      hgraphSquare⟩

variable (FL : End (D.group x))
  (lowerAction : MulAction.stabilizer A x →* MulAut (fixedPoints k FL))
  {TD : Type} [Group TD] (FD : TD →* TD)
  (series : TD → Set (Irr (fixedPoints k FL)))
  (dual : MulAction.stabilizer A x → TD → TD)
  (hcovariance : ∀ a t chi, chi ∈ series t ↔
    Irr.automorphism (lowerAction a) chi ∈ series (dual a t))
  (hrational : ∀ z, FD z = z → ∀ t, series (z * t * z⁻¹) = series t)

include himage hq hkernel hinner hg hv hfieldRep hgraphRep
  hselected hL hgammaL hpsiImage hcovariance hrational in
theorem original_pair_words
    (t zF zG : TD) (hzF : FD zF = zF) (hzG : FD zG = zG)
    (hdualF : ∀ ha : fieldWord ∈ MulAction.stabilizer A x,
      dual ⟨fieldWord, ha⟩ t = zF * t * zF⁻¹)
    (hdualG : ∀ ha : graphWord ∈ MulAction.stabilizer A x,
      dual ⟨graphWord, ha⟩ t = zG * t * zG⁻¹) :
    fieldWord ∈ pairStabilizer x lowerAction (series t) ∧
      graphWord ∈ pairStabilizer x lowerAction (series t) := by
  obtain ⟨hf, hg'⟩ := original_levi_words k G Greg D x representative himage
    ireg I regularPoints projection q hq hkernel hinner phi gamma w h hg v hv
    fieldWord graphWord hfieldRep hgraphRep i0 psiL gammaL hselected hL hgammaL hpsiImage
  exact ⟨mem_pair_of_dual_conjugacy x lowerAction FD series dual hcovariance hrational
      t fieldWord hf zF hzF (hdualF hf),
    mem_pair_of_dual_conjugacy x lowerAction FD series dual hcovariance hrational
      t graphWord hg' zG hzG (hdualG hg')⟩

end Feit.E6O7OriginalPairWordsR45
