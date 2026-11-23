import Feit.EvenSymplecticNormalizedOrdinaryKernelR66
import Feit.ProperLeviFrobeniusComparisonR35
import Feit.HomogeneousSkewLangTranslationR8
import Feit.HomogeneousLangFiberProductActionR8
import Feit.HomogeneousSkewOriginalSemidirectR8
import Feit.SkewLeviOriginalContractionTransportR9
import Feit.CyclicLiftQuotientR14
import Feit.CyclicCharacterStabilizerR12

/-! One SAME-u original normal-product comparison. The positive image family
has coordinate zero literally equal to the normalized original U/Q. Its image
normalizers and equivariant reduction are constructed here. Both canonical
orbit presentations are transported explicitly before the one R35 comparison.
The constant geometry is the original cyclic-product geometry, not an arbitrary
Geometry/Input. The precise original quotient/image/BDR inputs remain explicit;
finite Levi stability alone does not populate those scheme inputs. No matched
realization or hComparison is an assumption. This WORK source is uncompiled. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenSymplecticNormalizedNormalComparisonR66
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousQuotientOrbitR8 HomogeneousQuotientTranslationsR8
open ClassicalCompactSupportInterfaceR8 CyclicAutomorphismAmbient
open CyclicQuotientActionExtension CategoricalSkewAmbientActionR8
open CategoricalSkewAmbientCommutationR8 CategoricalSkewRadicalActionR8
open SkewEndomorphismNaturalityR8 SkewGroupSchemeFixedR8
open GroupSchemeConjugatedFixedInclusionR12 VirtualFiberProduct

local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

-- A small typed composition proof keeps the actual scheme reductions opaque
-- while assembling the three already constructed equivariance squares.
private theorem action_square_three {C : Type*} [Category C]
    {X0 X1 X2 X3 : C}
    (a0 : X0 ⟶ X0) (a1 : X1 ⟶ X1) (a2 : X2 ⟶ X2) (a3 : X3 ⟶ X3)
    (e01 : X0 ≅ X1) (e12 : X1 ≅ X2) (e23 : X2 ≅ X3)
    (h01 : a0 ≫ e01.hom = e01.hom ≫ a1)
    (h12 : a1 ≫ e12.hom = e12.hom ≫ a2)
    (h23 : a2 ≫ e23.hom = e23.hom ≫ a3) :
    a0 ≫ (e01 ≪≫ e12 ≪≫ e23).hom = (e01 ≪≫ e12 ≪≫ e23).hom ≫ a3 := by
  change a0 ≫ (e01.hom ≫ (e12.hom ≫ e23.hom)) =
    (e01.hom ≫ (e12.hom ≫ e23.hom)) ≫ a3
  calc
    _ = ((a0 ≫ e01.hom) ≫ e12.hom) ≫ e23.hom := by simp only [Category.assoc]
    _ = ((e01.hom ≫ a1) ≫ e12.hom) ≫ e23.hom := by rw [h01]
    _ = (e01.hom ≫ (a1 ≫ e12.hom)) ≫ e23.hom := by simp only [Category.assoc]
    _ = (e01.hom ≫ (e12.hom ≫ a2)) ≫ e23.hom := by rw [h12]
    _ = (e01.hom ≫ e12.hom) ≫ (a2 ≫ e23.hom) := by simp only [Category.assoc]
    _ = (e01.hom ≫ e12.hom) ≫ (e23.hom ≫ a3) := by rw [h23]
    _ = _ := by simp only [Category.assoc]

-- Assemble the exact concrete record through a generic typed constructor.
-- This changes elaboration packaging only; the three maps and squares are
-- still supplied by the original construction below, with no new public input.
private def context_of_three
    {k : Type} [Field k] {B : Type} [Group B]
    (X0 X3 : Geometry k) {X1 X2 : Over (Spec (CommRingCat.of k))}
    (a0 : B →* Aut X0.obj) (a1 : B →* Aut X1)
    (a2 : B →* Aut X2) (a3 : B →* Aut X3.obj)
    (e01 : X0.obj ≅ X1) (e12 : X1 ≅ X2) (e23 : X2 ≅ X3.obj)
    (h01 : ∀ g, (a0 g).hom ≫ e01.hom = e01.hom ≫ (a1 g).hom)
    (h12 : ∀ g, (a1 g).hom ≫ e12.hom = e12.hom ≫ (a2 g).hom)
    (h23 : ∀ g, (a2 g).hom ≫ e23.hom = e23.hom ≫ (a3 g).hom) :
    CompactSupportEquivariantContextR9.Input k B where
  source := X0
  target := X3
  reduction := e01 ≪≫ e12 ≪≫ e23
  sourceAction := a0
  targetAction := a3
  square := fun g => action_square_three
    (a0 g).hom (a1 g).hom (a2 g).hom (a3 g).hom
    e01 e12 e23 (h01 g) (h12 g) (h23 g)

private def cyclicLowerEquiv {S : Type} [Group S] (psi : MulAut S)
    (L : Subgroup S) (hL : L.map psi.toMonoidHom = L) :
    L ≃* (normal psi).subgroupOf (CyclicLiftQuotientR14.carrier psi L 1) := by
  have hInt : normal psi ⊓ CyclicLiftQuotientR14.carrier psi L 1 =
      CyclicLiftGeometryR14.lower psi L := by
    rw [inf_comm]
    exact CyclicLiftQuotientR14.intersection psi L 1 hL (Subgroup.one_mem _)
      (orderOf psi) rfl (map_one psi) (by simp)
  exact SkewLeviOriginalContractionTransportR9.lowerEquiv _ _
    ((CyclicLiftGeometryR14.lowerEquiv psi L).trans
      (MulEquiv.subgroupCongr hInt.symm))

private def operatorCoordinates {S : Type} [Group S] (M : Subgroup S) (u : S)
    (R : (M → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure)) :
    (M.map (MulAut.conj u⁻¹).toMonoidHom → cyclotomicClosure) →ₗ[cyclotomicClosure]
      (S → cyclotomicClosure) where
  toFun v := fun n => R (fun m => v ((MulAut.conj u⁻¹).subgroupMap M m))
    ((MulAut.conj u⁻¹).symm n)
  map_add' v w := by
    funext n
    change R ((fun m => v ((MulAut.conj u⁻¹).subgroupMap M m)) +
      (fun m => w ((MulAut.conj u⁻¹).subgroupMap M m))) ((MulAut.conj u⁻¹).symm n) = _
    rewrite [map_add]
    rfl
  map_smul' c v := by
    funext n
    change R (c • (fun m => v ((MulAut.conj u⁻¹).subgroupMap M m)))
      ((MulAut.conj u⁻¹).symm n) = _
    rewrite [map_smul]
    rfl

private theorem translation_orbit_square
    (k : Type) [Field k]
    {G U J : Grp (Over (Spec (CommRingCat.of k)))}
    (i : U ⟶ G) (j : J ⟶ G)
    (Q : QuotientData k G U i) (T : QuotientData k G J j)
    (W : QuotientData k G (GroupSchemeIntersectionR8.group k i j)
      (GroupSchemeIntersectionR8.inclusion k i j))
    (o o' : W.quotient ⟶ Q.quotient ⨯ T.quotient) (h : o = o')
    (ho : W.quotientMap ≫ o = prod.lift Q.quotientMap T.quotientMap)
    (ho' : W.quotientMap ≫ o' = prod.lift Q.quotientMap T.quotientMap)
    (F : G ⟶ G) (step : U ⟶ J) (hsq : i ≫ F = step ≫ j)
    {N M : Type} [Group N] [Group M]
    (a : N →* (base k ⟶ G.X)) (b : M →* (base k ⟶ G.X))
    (s : M → Aut U) (t : M → Aut J)
    (hs : ∀ m, Normalizes k (i := i) (b m) (s m).hom)
    (ht : ∀ m, Normalizes k (i := j) (b m) (t m).hom)
    (ha : ∀ n, a n ≫ F.hom.hom = a n)
    (hb : ∀ m, b m ≫ F.hom.hom = b m) (x : N × M) :
    (HomogeneousLangTranslationActionR8.action k i j Q T W o ho F step hsq
      a b s t hs ht ha hb x).hom ≫
        (eqToIso (congrArg (fun z => HomogeneousLangFiberR8.locus k Q T F step hsq z) h)).hom =
      (eqToIso (congrArg (fun z => HomogeneousLangFiberR8.locus k Q T F step hsq z) h)).hom ≫
        (HomogeneousLangTranslationActionR8.action k i j Q T W o' ho' F step hsq
          a b s t hs ht ha hb x).hom := by
  subst o'
  simp

variable (k : Type) [Field k] [IsAlgClosed k]
variable {G U J : Grp (Over (Spec (CommRingCat.of k)))}
variable {S : Type} [Group S] [Fintype S]
variable (eta : S →* (base k ⟶ G.X)) (M : Subgroup S) (u : S)
variable (i : U ⟶ G) (j : J ⟶ G) (F : G ⟶ G)
variable (step : U ⟶ J) (hstep : i ≫ F = step ≫ j)
variable (hEtaF : ∀ n : S, eta n ≫ F.hom.hom = eta n)
variable (s : M → Aut U)
variable (hs : ∀ m : M, Normalizes k (i := i) (eta (m : S)) (s m).hom)
variable (hi0 : IsClosedImmersion i.hom.hom.left)
variable (hj0 : IsClosedImmersion j.hom.hom.left)
local notation "ip" => conjugatedInclusion k i ((eta u)⁻¹)
local notation "jp" => conjugatedInclusion k j ((eta u)⁻¹)
local notation "MP" => M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))
local notation "eM" => MulEquiv.subgroupMap (MulAut.conj u⁻¹) M
variable (hi : IsClosedImmersion (conjugatedInclusion k i ((eta u)⁻¹)).hom.hom.left)
variable (hj : IsClosedImmersion (conjugatedInclusion k j ((eta u)⁻¹)).hom.hom.left)
variable (hft : LocallyOfFiniteType G.X.hom) (hqc : QuasiCompact G.X.hom)
variable (haff : IsAffine G.X.left) (hred : IsReduced G.X.left)
variable (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
variable (hOrbit : ReducedOrbitImmersionInputR8.Statement k)
variable (Q0 : QuotientData k G U i) (T0 : QuotientData k G J j)
variable (Q : QuotientData k G U (conjugatedInclusion k i ((eta u)⁻¹))) (T : QuotientData k G J (conjugatedInclusion k j ((eta u)⁻¹)))
variable (hImage0 : (i ≫ F).hom.hom.left.ker = j.hom.hom.left.ker)
variable (hImage : ((conjugatedInclusion k i ((eta u)⁻¹)) ≫ F).hom.hom.left.ker = (conjugatedInclusion k j ((eta u)⁻¹)).hom.hom.left.ker)
local notation "hF" => EvenSymplecticNormalizedOrdinaryGeometryR66.normalized_step
  k eta u i j F step hstep hEtaF
local notation "bM" => MonoidHom.comp eta (Subgroup.subtype MP)
local notation "cBase" => (fun m : MP => s (MulEquiv.symm eM m))
local notation "hcBase" => EvenSymplecticNormalizedOrdinaryGeometryR66.lower_normalizes
  k eta M u i s hs
local notation "c0" => EvenSymplecticNormalizedOrdinaryGeometryR66.imageAction
  k eta M u i j F s hs hj hImage
local notation "hc0" => EvenSymplecticNormalizedOrdinaryGeometryR66.image_normalizes
  k eta M u i j F hEtaF s hs hj hImage
local notation "Xordinary" => EvenSymplecticNormalizedOrdinaryGeometryR66.ordinaryGeometry
  k eta u i j F step hstep hEtaF hi hj hft hqc haff hred hQuotient hOrbit Q T
local notation "Aordinary" => EvenSymplecticNormalizedOrdinaryGeometryR66.ordinaryAction
  k eta M u i j F step hstep hEtaF s hs hi hj hft hqc haff hred hQuotient hOrbit Q T hImage

/- Actual positive images of the SAME normalized radical; zero is definitionally U/ip/Q. -/
variable (rGeom : ℕ) (psiScheme : End G)
variable (hPositiveReturn : (psiScheme ^ (rGeom + 1) : End G) = F)
variable (Htail : Fin rGeom → Grp (Over (Spec (CommRingCat.of k))))
variable (iTail : ∀ t, Htail t ⟶ G)
variable (hTailClosed : ∀ t, IsClosedImmersion (iTail t).hom.hom.left)
variable (hTailImage : ∀ t,
  ((conjugatedInclusion k i ((eta u)⁻¹)) ≫ (psiScheme ^ (t.val + 1) : End G)).hom.hom.left.ker = (iTail t).hom.hom.left.ker)
variable (hUft : LocallyOfFiniteType U.X.hom) (hUqc : QuasiCompact U.X.hom)
variable (hJft : LocallyOfFiniteType J.X.hom) (hJqc : QuasiCompact J.X.hom)
variable (hTailFT : ∀ t, LocallyOfFiniteType (Htail t).X.hom)
variable (hTailQC : ∀ t, QuasiCompact (Htail t).X.hom)
variable (Qtail : ∀ t, QuotientData k G (Htail t) (iTail t))
local notation "VH" => (fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)
local notation "vi" => (fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) => VH t ⟶ G) ip iTail t)
local notation "vhi" => (fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) =>
    IsClosedImmersion (Over.Hom.left (Mon.Hom.hom (InducedCategory.Hom.hom (vi t))))) hi hTailClosed t)
local notation "vQ" => (fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) =>
    QuotientData k G (VH t) (vi t)) Q Qtail t)
local notation "vft" => (fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) =>
    LocallyOfFiniteType (Over.hom (Grp.X (VH t)))) hUft hTailFT t)
local notation "vqc" => (fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) =>
    QuasiCompact (Over.hom (Grp.X (VH t)))) hUqc hTailQC t)
variable (ss : ∀ t : Fin rGeom, ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) t.castSucc ⟶ ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) t.succ)
variable (s0 : ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) (Fin.last rGeom) ⟶ J)
variable (hss : ∀ t : Fin rGeom, ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) => ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) t ⟶ G) (conjugatedInclusion k i ((eta u)⁻¹)) iTail t)) t.castSucc ≫ psiScheme = ss t ≫ ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) => ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) t ⟶ G) (conjugatedInclusion k i ((eta u)⁻¹)) iTail t)) t.succ)
variable (hs0 : ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) => ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) t ⟶ G) (conjugatedInclusion k i ((eta u)⁻¹)) iTail t)) (Fin.last rGeom) ≫ psiScheme = s0 ≫ (conjugatedInclusion k j ((eta u)⁻¹)))

private def tailAction (t : Fin rGeom) : MP →* Aut (Htail t) := by
  letI := hTailClosed t
  exact GroupSchemeImageNormalizerR8.action k ip (iTail t)
    (psiScheme ^ (t.val + 1)) (hTailImage t) bM cBase hcBase

local notation "ct" => tailAction k eta M u i s hs rGeom psiScheme Htail iTail hTailClosed hTailImage
local notation "cH" => (fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) => MP → Aut (VH t))
    cBase (fun q m => ct q m) t)

private theorem imageFamily_normalizes (t : Fin (rGeom + 1)) (m : MP) :
    Normalizes k (i := vi t) (bM m ≫ (psiScheme ^ t.val : End G).hom.hom) (cH t m).hom := by
  refine Fin.cases ?_ (fun q => ?_) t
  · change Normalizes k (i := ip)
      (eta (m : S) ≫ (𝟙 G.X)) (s ((eM).symm m)).hom
    simpa only [Category.comp_id] using (hcBase m)
  · letI := hTailClosed q
    exact GroupSchemeImageNormalizerR8.normalizes k ip (iTail q)
      (psiScheme ^ (q.val + 1)) (hTailImage q) bM cBase hcBase m

local notation "hcH" => imageFamily_normalizes k eta M u i s hs rGeom psiScheme
  Htail iTail hTailClosed hTailImage
local notation "VG" => (fun _ : Fin (rGeom + 1) => G)
local notation "VJ" => HomogeneousQuotientSkewWordR8.targetGroup k rGeom VH J
local notation "vj" => HomogeneousQuotientSkewWordR8.targetInclusion k rGeom G VH J vi jp
local notation "VGprod" => (∏ᶜ VG)
local notation "vIncl" => HomogeneousQuotientFiniteProductR8.inclusion k (Fin (rGeom + 1)) VG VH vi
local notation "vJIncl" => HomogeneousQuotientFiniteProductR8.inclusion k (Fin (rGeom + 1)) VG VJ vj
local notation "vSkew" => HomogeneousQuotientProductNaturalityR8.groupMap k (Fin (rGeom + 1)) VG VG
  (HomogeneousQuotientSkewWordR8.predecessor rGeom)
  (HomogeneousQuotientSkewWordR8.ambientStep k rGeom G (Iso.refl G) psiScheme)
local notation "vStep" => HomogeneousQuotientProductNaturalityR8.groupMap k (Fin (rGeom + 1)) VH VJ
  (HomogeneousQuotientSkewWordR8.predecessor rGeom)
  (HomogeneousQuotientSkewWordR8.subgroupStep k rGeom VH J s0 ss)

include hs0 in
private theorem terminal_square :
    vi (Fin.last rGeom) ≫ (psiScheme ≫ (Iso.refl G).inv) = s0 ≫ jp := by
  simpa only [Iso.refl_inv, Category.comp_id] using hs0

local notation "vh0" => terminal_square k eta u i j rGeom psiScheme Htail iTail s0 hs0
local notation "vSquare" => HomogeneousQuotientProductNaturalityR8.inclusion_square k (Fin (rGeom + 1))
  VG VH VG VJ vi vj (HomogeneousQuotientSkewWordR8.predecessor rGeom)
  (HomogeneousQuotientSkewWordR8.ambientStep k rGeom G (Iso.refl G) psiScheme)
  (HomogeneousQuotientSkewWordR8.subgroupStep k rGeom VH J s0 ss)
  (HomogeneousQuotientSkewWordR8.step_square k rGeom G VH J vi jp (Iso.refl G)
    psiScheme s0 ss vh0 hss)
variable (vClosed : IsClosedImmersion (HomogeneousQuotientFiniteProductR8.inclusion k (Fin (rGeom + 1)) ((fun _ : Fin (rGeom + 1) => G)) ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) => ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) t ⟶ G) (conjugatedInclusion k i ((eta u)⁻¹)) iTail t))).hom.hom.left)
variable (vJClosed : IsClosedImmersion (HomogeneousQuotientFiniteProductR8.inclusion k (Fin (rGeom + 1)) ((fun _ : Fin (rGeom + 1) => G)) (HomogeneousQuotientSkewWordR8.targetGroup k rGeom ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) J) (HomogeneousQuotientSkewWordR8.targetInclusion k rGeom G ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) J ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) => ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) t ⟶ G) (conjugatedInclusion k i ((eta u)⁻¹)) iTail t)) (conjugatedInclusion k j ((eta u)⁻¹)))).hom.hom.left)
variable (vAmbientFT : LocallyOfFiniteType ((∏ᶜ ((fun _ : Fin (rGeom + 1) => G)))).X.hom)
variable (vAmbientQC : QuasiCompact ((∏ᶜ ((fun _ : Fin (rGeom + 1) => G)))).X.hom)
variable (vAmbientAff : IsAffine ((∏ᶜ ((fun _ : Fin (rGeom + 1) => G)))).X.left) (vAmbientRed : IsReduced ((∏ᶜ ((fun _ : Fin (rGeom + 1) => G)))).X.left)
variable (QG : QuotientData k ((∏ᶜ ((fun _ : Fin (rGeom + 1) => G)))) (∏ᶜ ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t))) (HomogeneousQuotientFiniteProductR8.inclusion k (Fin (rGeom + 1)) ((fun _ : Fin (rGeom + 1) => G)) ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) => ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) t ⟶ G) (conjugatedInclusion k i ((eta u)⁻¹)) iTail t))))
variable (RG : QuotientData k ((∏ᶜ ((fun _ : Fin (rGeom + 1) => G)))) (∏ᶜ (HomogeneousQuotientSkewWordR8.targetGroup k rGeom ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) J)) (HomogeneousQuotientFiniteProductR8.inclusion k (Fin (rGeom + 1)) ((fun _ : Fin (rGeom + 1) => G)) (HomogeneousQuotientSkewWordR8.targetGroup k rGeom ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) J) (HomogeneousQuotientSkewWordR8.targetInclusion k rGeom G ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) J ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) => ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) t ⟶ G) (conjugatedInclusion k i ((eta u)⁻¹)) iTail t)) (conjugatedInclusion k j ((eta u)⁻¹)))))
local notation "VP" => intersectionQuotient k vIncl vJIncl vClosed vJClosed
  vAmbientFT vAmbientQC vAmbientAff hQuotient
variable (Sprod : QuotientData k ((∏ᶜ ((fun _ : Fin (rGeom + 1) => G))))
  (∏ᶜ fun t => pullback (((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) => ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) t ⟶ G) (conjugatedInclusion k i ((eta u)⁻¹)) iTail t)) t) ((HomogeneousQuotientSkewWordR8.targetInclusion k rGeom G ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) J ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) => ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) t ⟶ G) (conjugatedInclusion k i ((eta u)⁻¹)) iTail t)) (conjugatedInclusion k j ((eta u)⁻¹))) t))
  (HomogeneousQuotientFiniteProductR8.inclusion k (Fin (rGeom + 1)) ((fun _ : Fin (rGeom + 1) => G))
    (fun t => pullback (((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) => ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) t ⟶ G) (conjugatedInclusion k i ((eta u)⁻¹)) iTail t)) t) ((HomogeneousQuotientSkewWordR8.targetInclusion k rGeom G ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) J ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) => ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) t ⟶ G) (conjugatedInclusion k i ((eta u)⁻¹)) iTail t)) (conjugatedInclusion k j ((eta u)⁻¹))) t)) (fun t => pullback.fst (((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) => ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) t ⟶ G) (conjugatedInclusion k i ((eta u)⁻¹)) iTail t)) t) ((HomogeneousQuotientSkewWordR8.targetInclusion k rGeom G ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) J ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) => ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) t ⟶ G) (conjugatedInclusion k i ((eta u)⁻¹)) iTail t)) (conjugatedInclusion k j ((eta u)⁻¹))) t) ≫ ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) => ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) t ⟶ G) (conjugatedInclusion k i ((eta u)⁻¹)) iTail t)) t)))
variable (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement k)
local notation "vo" => HomogeneousQuotientIntersectionMapR8.orbit k vIncl vJIncl QG RG VP
local notation "vho" => HomogeneousQuotientIntersectionMapR8.orbit_square k vIncl vJIncl QG RG VP
local notation "vcan" => canonicalOrbit k vIncl vJIncl vClosed vJClosed
  vAmbientFT vAmbientQC vAmbientAff hQuotient QG RG
local notation "vhcan" => canonicalOrbit_square k vIncl vJIncl vClosed vJClosed
  vAmbientFT vAmbientQC vAmbientAff hQuotient QG RG
local notation "Yvary" => HomogeneousLangGeometryR8.geometry k vIncl vJIncl vClosed vJClosed
  vAmbientFT vAmbientQC vAmbientAff vAmbientRed hQuotient hOrbit QG RG vSkew vStep vSquare
local notation "va" => MonoidHom.comp (HomogeneousSkewLangTranslationR8.pointTuple k rGeom G psiScheme) eta
local notation "vb" => MonoidHom.comp (HomogeneousSkewLangTranslationR8.pointTuple k rGeom G psiScheme) bM
local notation "vcJ" => HomogeneousSkewLangTranslationR8.targetRestriction k rGeom VH J cH c0
local notation "vs" => HomogeneousLangProductTranslationDataR8.sourceRestriction k (Fin (rGeom + 1)) VH cH
local notation "vt" => HomogeneousLangProductTranslationDataR8.targetRestriction k (Fin (rGeom + 1)) VJ vcJ
local notation "vch" => HomogeneousSkewLangTranslationR8.component_normalizes k rGeom G VH vi psiScheme bM cH hcH
local notation "vcj" => HomogeneousSkewLangTranslationR8.target_normalizes k rGeom G VH J vi jp psiScheme bM cH c0 hcH hc0
local notation "vhs" => HomogeneousLangProductTranslationDataR8.source_normalizes
  k (Fin (rGeom + 1)) VG VH vi vb cH vch
local notation "vht" => HomogeneousLangProductTranslationDataR8.target_normalizes
  k (Fin (rGeom + 1)) VG VJ vj vb vcJ vcj

include hPositiveReturn in
private theorem positive_return :
    (psiScheme ^ (rGeom + 1) : End G) = F ≫ (Iso.refl G).hom := by
  simpa only [Iso.refl_hom, Category.comp_id] using hPositiveReturn

local notation "vreturn" => positive_return (k := k) F rGeom psiScheme hPositiveReturn
local notation "vha" => (fun n => HomogeneousSkewLangTranslationR8.pointTuple_fixed
  k rGeom G psiScheme (Iso.refl G) F vreturn (eta n) (hEtaF n))
local notation "vhb" => (fun m : MP => HomogeneousSkewLangTranslationR8.pointTuple_fixed
  k rGeom G psiScheme (Iso.refl G) F vreturn (bM m) (hEtaF (m : S)))
local notation "Avary" => HomogeneousLangTranslationActionR8.action k vIncl vJIncl QG RG VP
  vcan vhcan vSkew vStep vSquare va vb vs vt vhs vht vha vhb
local notation "Araw" => HomogeneousSkewLangTranslationR8.productAction k rGeom G VH J vi jp
  (Iso.refl G) psiScheme s0 ss vh0 hss F vreturn QG RG VP eta bM hEtaF
  (fun m : MP => hEtaF (m : S)) cH c0 hcH hc0
local notation "ArawOrdinary" => HomogeneousSkewLangTranslationR8.originalAction k rGeom G VH J vi jp
  vhi hj hft hqc haff hQuotient vQ T psiScheme F step hF eta bM hEtaF
  (fun m : MP => hEtaF (m : S)) cH c0 hcH hc0
local notation "rawReduction" => HomogeneousSkewLangProductR8.reductionIso k rGeom G VH J vi jp
  vhi hj hft hqc haff vft vqc hJft hJqc hQuotient vQ T (Iso.refl G) psiScheme
  s0 ss vh0 hss F step hF vreturn QG RG VP Sprod hProduct

-- These are the SAME original local orbit-transport proofs, checked in
-- separate declaration commands at the unchanged default heartbeat budget.
-- Their finite original context is included explicitly to avoid hidden-notation
-- section-variable loss; no new public geometry or equivariance premise is added.
local notation "comparisonYIso" => eqToIso (congrArg
  (fun o => HomogeneousLangFiberR8.locus k QG RG vSkew vStep vSquare o)
  (HomogeneousQuotientIntersectionMapR8.canonicalOrbit_eq k vIncl vJIncl QG RG
    vClosed vJClosed vAmbientFT vAmbientQC vAmbientAff hQuotient))
local notation "comparisonXIso" => eqToIso (congrArg
  (fun o => HomogeneousLangFiberR8.locus k Q T F step hF o)
  (Eq.symm (HomogeneousQuotientIntersectionMapR8.canonicalOrbit_eq k ip jp Q T
    hi hj hft hqc haff hQuotient)))

include k G U J S eta M u i j F step hstep hEtaF s hs hi0 hj0 hi hj hft hqc haff hred hQuotient hOrbit Q0 T0 Q T hImage0 hImage rGeom psiScheme hPositiveReturn Htail iTail hTailClosed hTailImage hUft hUqc hJft hJqc hTailFT hTailQC Qtail ss s0 hss hs0 vClosed vJClosed vAmbientFT vAmbientQC vAmbientAff vAmbientRed QG RG Sprod hProduct in
private theorem varying_orbit_transport_square (x : S × MP) :
    (Avary x).hom ≫ (comparisonYIso).hom =
      (comparisonYIso).hom ≫ (Araw x).hom := by
  exact translation_orbit_square k vIncl vJIncl QG RG VP vcan vo
    (HomogeneousQuotientIntersectionMapR8.canonicalOrbit_eq k vIncl vJIncl QG RG
    vClosed vJClosed vAmbientFT vAmbientQC vAmbientAff hQuotient) vhcan vho
    vSkew vStep vSquare va vb vs vt vhs vht vha vhb x

include k G U J S eta M u i j F step hstep hEtaF s hs hi0 hj0 hi hj hft hqc haff hred hQuotient hOrbit Q0 T0 Q T hImage0 hImage rGeom psiScheme hPositiveReturn Htail iTail hTailClosed hTailImage hUft hUqc hJft hJqc hTailFT hTailQC Qtail ss s0 hss hs0 vClosed vJClosed vAmbientFT vAmbientQC vAmbientAff vAmbientRed QG RG Sprod hProduct in
private theorem ordinary_orbit_transport_square (x : S × MP) :
    (ArawOrdinary x).hom ≫ (comparisonXIso).hom =
      (comparisonXIso).hom ≫ (Aordinary x).hom := by
  exact translation_orbit_square k ip jp Q T
    (intersectionQuotient k ip jp hi hj hft hqc haff hQuotient)
    _ _ (HomogeneousQuotientIntersectionMapR8.canonicalOrbit_eq k ip jp Q T
    hi hj hft hqc haff hQuotient).symm
    (HomogeneousQuotientIntersectionMapR8.orbit_square k ip jp Q T
      (intersectionQuotient k ip jp hi hj hft hqc haff hQuotient))
    (canonicalOrbit_square k ip jp hi hj hft hqc haff hQuotient Q T)
    F step hF eta bM cBase c0 hcBase hc0 hEtaF (fun m => hEtaF (m : S)) x

/- Literal original constant construction, with its canonical finite coordinates. -/
variable (phi : MulAut S) (chi : Irr S)
local notation "selected" => phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))
variable (hMP : (M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))).map (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))).toMonoidHom = (M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))))
local notation "NC" => normal selected
local notation "BC" => CyclicLiftQuotientR14.carrier selected MP 1
local notation "MC" => Subgroup.subgroupOf NC BC
local notation "cb" => CyclicLiftQuotientR14.generator selected MP 1
local notation "eLower" => cyclicLowerEquiv selected MP hMP
local notation "finiteAction" => SkewLeviFiberProduct.action NC BC
variable (K : (Subgroup.subgroupOf (normal (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)))) (CyclicLiftQuotientR14.carrier (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))) 1)) →* Aut G) (sU : (Subgroup.subgroupOf (normal (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)))) (CyclicLiftQuotientR14.carrier (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))) 1)) → Aut U)
variable (hsU : ∀ m, (conjugatedInclusion k i ((eta u)⁻¹)) ≫ (K m).hom = (sU m).hom ≫ (conjugatedInclusion k i ((eta u)⁻¹)))
variable (horder : orderOf (QuotientGroup.mk' (Subgroup.subgroupOf (normal (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)))) (CyclicLiftQuotientR14.carrier (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))) 1)) (CyclicLiftQuotientR14.generator (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))) 1)) = rGeom + 1)
variable (hgen : Subgroup.zpowers (QuotientGroup.mk' (Subgroup.subgroupOf (normal (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)))) (CyclicLiftQuotientR14.carrier (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))) 1)) (CyclicLiftQuotientR14.generator (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))) 1)) = ⊤)
variable (hpsi : ∀ m, (K m).hom ≫ psiScheme =
  psiScheme ≫ (K (conjugationAction (Subgroup.subgroupOf (normal (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)))) (CyclicLiftQuotientR14.carrier (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))) 1)) (CyclicLiftQuotientR14.generator (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))) 1) m)).hom)
local notation "CPG" => CyclicEndomorphismFixedR8.product G (rGeom + 1)
local notation "CPU" => CyclicEndomorphismFixedR8.product U (rGeom + 1)
local notation "ci" => SkewEndomorphismNaturalityR8.productMap ip (rGeom + 1)
local notation "cPhi" => skewEnd G (K (powerElement MC cb)) psiScheme (rGeom + 1)
variable {JC : Grp (Over (Spec (CommRingCat.of k)))} (cj : JC ⟶ (CyclicEndomorphismFixedR8.product G (rGeom + 1)))
variable (chiClosed : IsClosedImmersion (SkewEndomorphismNaturalityR8.productMap (conjugatedInclusion k i ((eta u)⁻¹)) (rGeom + 1)).hom.hom.left)
variable [chjClosed : IsClosedImmersion cj.hom.hom.left]
variable (cft : LocallyOfFiniteType (CyclicEndomorphismFixedR8.product G (rGeom + 1)).X.hom) (cqc : QuasiCompact (CyclicEndomorphismFixedR8.product G (rGeom + 1)).X.hom)
variable (caff : IsAffine (CyclicEndomorphismFixedR8.product G (rGeom + 1)).X.left) (cred : IsReduced (CyclicEndomorphismFixedR8.product G (rGeom + 1)).X.left)
variable (CQ : QuotientData k (CyclicEndomorphismFixedR8.product G (rGeom + 1)) (CyclicEndomorphismFixedR8.product U (rGeom + 1)) (SkewEndomorphismNaturalityR8.productMap (conjugatedInclusion k i ((eta u)⁻¹)) (rGeom + 1))) (CT : QuotientData k (CyclicEndomorphismFixedR8.product G (rGeom + 1)) JC cj)
variable (cstep : (CyclicEndomorphismFixedR8.product U (rGeom + 1)) ⟶ JC) (hcstep : (SkewEndomorphismNaturalityR8.productMap (conjugatedInclusion k i ((eta u)⁻¹)) (rGeom + 1)) ≫ (skewEnd G (K (powerElement (Subgroup.subgroupOf (normal (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)))) (CyclicLiftQuotientR14.carrier (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))) 1)) (CyclicLiftQuotientR14.generator (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))) 1))) psiScheme (rGeom + 1)) = cstep ≫ cj)
variable (hcImage : ((SkewEndomorphismNaturalityR8.productMap (conjugatedInclusion k i ((eta u)⁻¹)) (rGeom + 1)) ≫ (skewEnd G (K (powerElement (Subgroup.subgroupOf (normal (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)))) (CyclicLiftQuotientR14.carrier (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))) 1)) (CyclicLiftQuotientR14.generator (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))) 1))) psiScheme (rGeom + 1))).hom.hom.left.ker = cj.hom.hom.left.ker)
local notation "CW" => intersectionQuotient k ci cj chiClosed chjClosed cft cqc caff hQuotient
local notation "Co" => canonicalOrbit k ci cj chiClosed chjClosed cft cqc caff hQuotient CQ CT
local notation "Cho" => canonicalOrbit_square k ci cj chiClosed chjClosed cft cqc caff hQuotient CQ CT
local notation "Xconstant" => HomogeneousLangGeometryR8.geometry k ci cj chiClosed chjClosed
  cft cqc caff cred hQuotient hOrbit CQ CT cPhi cstep hcstep
local notation "etaN" => MonoidHom.comp eta (MulEquiv.toMonoidHom (MulEquiv.symm (normalEquiv selected)))
variable (hcPower : (psiScheme ^ (rGeom + 1) : End G) = F ≫ (K (powerElement (Subgroup.subgroupOf (normal (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)))) (CyclicLiftQuotientR14.carrier (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))) 1)) (CyclicLiftQuotientR14.generator (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))) 1))).hom)
variable (hcK : ∀ (m : (Subgroup.subgroupOf (normal (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)))) (CyclicLiftQuotientR14.carrier (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))) 1))) n, (MonoidHom.comp eta (MulEquiv.toMonoidHom (MulEquiv.symm (normalEquiv (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))))))) n ≫ (K m).hom.hom.hom = (MonoidHom.comp eta (MulEquiv.toMonoidHom (MulEquiv.symm (normalEquiv (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))))))) ((SkewLeviFiberProduct.action (normal (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)))) (CyclicLiftQuotientR14.carrier (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))) 1)) m n))
variable (hcb : ∀ n, (MonoidHom.comp eta (MulEquiv.toMonoidHom (MulEquiv.symm (normalEquiv (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))))))) n ≫ psiScheme.hom.hom = (MonoidHom.comp eta (MulEquiv.toMonoidHom (MulEquiv.symm (normalEquiv (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))))))) ((SkewLeviFiberProduct.action (normal (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)))) (CyclicLiftQuotientR14.carrier (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))) 1)) (CyclicLiftQuotientR14.generator (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))) 1) n))
local notation "cEtaTuple" => HomogeneousSkewOriginalPointCovarianceR8.tuple k rGeom G psiScheme etaN
local notation "ca" => ambientAction G MC cb K rGeom horder hgen
local notation "cu" => radicalRestriction ip MC cb K sU hsU rGeom horder hgen
local notation "hcu" => radical_square ip MC cb K sU hsU rGeom horder hgen
local notation "hcF" => ambient_commutes G MC cb K rGeom horder hgen psiScheme hpsi
local notation "cJAction" => HomogeneousLangImageActionR8.targetRestriction k ci cj cPhi hcImage ca cu hcu hcF
local notation "hcJAction" => HomogeneousLangImageActionR8.target_square k ci cj cPhi hcImage ca cu hcu hcF
local notation "hcov" => HomogeneousSkewOriginalPointCovarianceR8.covariance
  k rGeom G psiScheme etaN finiteAction MC cb K horder hgen hcK hcb
local notation "cEtaFixed" => (fun n : NC => hEtaF (MulEquiv.symm (normalEquiv selected) n))
local notation "htF" => HomogeneousSkewOriginalSemidirectR8.tuple_fixed
  k MC cb K rGeom psiScheme etaN F cEtaFixed hcPower
local notation "Aconstant" => HomogeneousLangFiberProductActionR8.action
  k ci cj CQ CT CW Co Cho cPhi cstep hcstep NC BC cEtaTuple ca cu cJAction hcu hcJAction hcov htF hcF
local notation "normalProductActual" => MonoidHom.comp (VirtualDiagonalCentralizer.normalProductInclusion NC BC)
  (MulEquiv.toMonoidHom (MulEquiv.prodCongr (normalEquiv selected) eLower))

include hi Q T Qtail hUft hUqc hJft hJqc hTailFT hTailQC Sprod hProduct in
set_option maxHeartbeats 400000 in
/-- The SAME-u varying projection and original ordinary DL input discharge the
universal comparison used by the original normal-product application. -/
theorem original_normal_product_comparison [CharP k 2]
    (C : PublishedCompactSupport k 2) (hSupport : SupportInput C)
    (hIso : IsomorphismTransportInput C) (ell : CoefficientPrime 2)
    (R : (M → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))
    (series : Set (Irr M)) (dBDR : ℕ)
    (hDL : ∀ theta ∈ series,
      FiniteBimoduleContractionR8.contract
        (eulerTrace C
          (HomogeneousLangGeometryR8.geometry k i j hi0 hj0 hft hqc haff hred
            hQuotient hOrbit Q0 T0 F step hstep) ell
          (HomogeneousLangTranslationActionR8.action k i j Q0 T0
            (intersectionQuotient k i j hi0 hj0 hft hqc haff hQuotient)
            (canonicalOrbit k i j hi0 hj0 hft hqc haff hQuotient Q0 T0)
            (canonicalOrbit_square k i j hi0 hj0 hft hqc haff hQuotient Q0 T0)
            F step hstep eta (eta.comp M.subtype) s
            (by
              letI := hj0
              exact fun m => GroupSchemeImageNormalizerR8.action k i j F hImage0 (eta.comp M.subtype) s hs m)
            hs (by
              intro m
              letI := hj0
              have ht := GroupSchemeImageNormalizerR8.normalizes k i j F hImage0
                (eta.comp M.subtype) s hs m
              have hfix : (eta.comp M.subtype) m ≫ F.hom.hom =
                  (eta.comp M.subtype) m := hEtaF (M.subtype m)
              rw [hfix] at ht
              exact ht)
            hEtaF (fun m => hEtaF (m : S)))) theta =
          fun n => (R theta.closureValue n : ℂ))
    (hBDR : ∀ thetaPrime : Irr MP,
      thetaPrime ∈ (pullbackIrr (eM).symm) '' series →
      FiniteBimoduleContractionR8.contract
        (fun x => eulerTrace C Xconstant ell Aconstant (normalProductActual x)) thetaPrime =
          fun n => (-1 : ℂ)^dBDR *
            FiniteBimoduleContractionR8.contract (eulerTrace C Yvary ell Avary) thetaPrime n) :
    ∀ thetaPrime : Irr MP, thetaPrime ∈ (pullbackIrr (eM).symm) '' series →
      FiniteBimoduleContractionR8.contract
        (fun x => eulerTrace C Xconstant ell Aconstant (normalProductActual x)) thetaPrime =
          fun n => (-1 : ℂ)^dBDR *
            (R (fun m => thetaPrime.closureValue (eM m)) ((MulAut.conj u⁻¹).symm n) : ℂ) := by
  classical
  trace "FEIT_TYPEC_V7_ENTRY"
  run_tac do
    let remaining ← Lean.getRemainingHeartbeats
    Lean.logInfo m!"FEIT_TYPEC_V11_HB_ENTRY remaining_user={remaining / 1000}"
  have hy := HomogeneousQuotientIntersectionMapR8.canonicalOrbit_eq k vIncl vJIncl QG RG
    vClosed vJClosed vAmbientFT vAmbientQC vAmbientAff hQuotient
  have hx := HomogeneousQuotientIntersectionMapR8.canonicalOrbit_eq k ip jp Q T
    hi hj hft hqc haff hQuotient
  trace "FEIT_TYPEC_V7_AFTER_ORBITS"
  let eY := eqToIso (congrArg
    (fun o => HomogeneousLangFiberR8.locus k QG RG vSkew vStep vSquare o) hy)
  let eX := eqToIso (congrArg
    (fun o => HomogeneousLangFiberR8.locus k Q T F step hF o) hx.symm)
  trace "FEIT_TYPEC_V7_AFTER_ISOS"
  have hY (x : S × MP) : (Avary x).hom ≫ eY.hom = eY.hom ≫ (Araw x).hom := by
    exact varying_orbit_transport_square
      (k := k) (G := G) (U := U) (J := J)
      (S := S) (eta := eta) (M := M) (u := u)
      (i := i) (j := j) (F := F) (step := step)
      (hstep := hstep) (hEtaF := hEtaF) (s := s) (hs := hs)
      (hi0 := hi0) (hj0 := hj0) (hi := hi) (hj := hj)
      (hft := hft) (hqc := hqc) (haff := haff) (hred := hred)
      (hQuotient := hQuotient) (hOrbit := hOrbit) (Q0 := Q0) (T0 := T0)
      (Q := Q) (T := T) (hImage0 := hImage0) (hImage := hImage)
      (rGeom := rGeom) (psiScheme := psiScheme) (hPositiveReturn := hPositiveReturn) (Htail := Htail)
      (iTail := iTail) (hTailClosed := hTailClosed) (hTailImage := hTailImage) (hUft := hUft)
      (hUqc := hUqc) (hJft := hJft) (hJqc := hJqc) (hTailFT := hTailFT)
      (hTailQC := hTailQC) (Qtail := Qtail) (ss := ss) (s0 := s0)
      (hss := hss) (hs0 := hs0) (vClosed := vClosed) (vJClosed := vJClosed)
      (vAmbientFT := vAmbientFT) (vAmbientQC := vAmbientQC) (vAmbientAff := vAmbientAff) (vAmbientRed := vAmbientRed)
      (QG := QG) (RG := RG) (Sprod := Sprod) (hProduct := hProduct) x
  trace "FEIT_TYPEC_V7_AFTER_HY"
  have hX (x : S × MP) : (ArawOrdinary x).hom ≫ eX.hom = eX.hom ≫ (Aordinary x).hom := by
    exact ordinary_orbit_transport_square
      (k := k) (G := G) (U := U) (J := J)
      (S := S) (eta := eta) (M := M) (u := u)
      (i := i) (j := j) (F := F) (step := step)
      (hstep := hstep) (hEtaF := hEtaF) (s := s) (hs := hs)
      (hi0 := hi0) (hj0 := hj0) (hi := hi) (hj := hj)
      (hft := hft) (hqc := hqc) (haff := haff) (hred := hred)
      (hQuotient := hQuotient) (hOrbit := hOrbit) (Q0 := Q0) (T0 := T0)
      (Q := Q) (T := T) (hImage0 := hImage0) (hImage := hImage)
      (rGeom := rGeom) (psiScheme := psiScheme) (hPositiveReturn := hPositiveReturn) (Htail := Htail)
      (iTail := iTail) (hTailClosed := hTailClosed) (hTailImage := hTailImage) (hUft := hUft)
      (hUqc := hUqc) (hJft := hJft) (hJqc := hJqc) (hTailFT := hTailFT)
      (hTailQC := hTailQC) (Qtail := Qtail) (ss := ss) (s0 := s0)
      (hss := hss) (hs0 := hs0) (vClosed := vClosed) (vJClosed := vJClosed)
      (vAmbientFT := vAmbientFT) (vAmbientQC := vAmbientQC) (vAmbientAff := vAmbientAff) (vAmbientRed := vAmbientRed)
      (QG := QG) (RG := RG) (Sprod := Sprod) (hProduct := hProduct) x
  trace "FEIT_TYPEC_V7_AFTER_HX"
  have hRaw (x : S × MP) : (Araw x).hom ≫ (rawReduction).hom =
      (rawReduction).hom ≫ (ArawOrdinary x).hom := by
    exact HomogeneousSkewLangTranslationR8.reduction_equivariant k rGeom G VH J vi jp
      vhi hj hft hqc haff vft vqc hJft hJqc hQuotient vQ T (Iso.refl G) psiScheme
      s0 ss vh0 hss F step hF vreturn QG RG VP Sprod hProduct eta bM hEtaF
      (fun m : MP => hEtaF (m : S)) cH c0 hcH hc0 x
  trace "FEIT_TYPEC_V7_AFTER_HRAW"
  run_tac do
    let remaining ← Lean.getRemainingHeartbeats
    Lean.logInfo m!"FEIT_TYPEC_V11_HB_AFTER_HRAW remaining_user={remaining / 1000}"
  let D : CompactSupportEquivariantContextR9.Input k (S × MP) :=
    context_of_three Yvary Xordinary Avary Araw ArawOrdinary Aordinary
      eY rawReduction eX hY hRaw hX
  trace "FEIT_TYPEC_V7_AFTER_D"
  have hKernel := EvenSymplecticNormalizedOrdinaryKernelR66.ordinary_kernel_and_operator_transport
    k eta M u i j F step hstep hEtaF s hs hi0 hj0 hi hj hft hqc haff hred
    hQuotient hOrbit Q0 T0 Q T hImage0 hImage C hSupport hIso ell R series hDL
  trace "FEIT_TYPEC_V7_AFTER_KERNEL"
  have hDLPrime : ∀ thetaPrime : Irr MP, thetaPrime ∈ (pullbackIrr (eM).symm) '' series →
      FiniteBimoduleContractionR8.contract (eulerTrace C D.target ell D.targetAction) thetaPrime =
        fun n => (operatorCoordinates M u R thetaPrime.realization.closureCharacter n : ℂ) := by
    intro thetaPrime htheta
    funext n
    exact hKernel.2.2 thetaPrime htheta n
  trace "FEIT_TYPEC_V7_BEFORE_R35"
  run_tac do
    let remaining ← Lean.getRemainingHeartbeats
    Lean.logInfo m!"FEIT_TYPEC_V11_HB_BEFORE_R35 remaining_user={remaining / 1000}"
  exact ProperLeviFrobeniusComparisonR35.comparison_from_equivariant_projection
    Nat.prime_two C hSupport hIso ell Xconstant Aconstant normalProductActual D
    (operatorCoordinates M u R) ((pullbackIrr (eM).symm) '' series) dBDR hBDR hDLPrime
  run_tac do
    let remaining ← Lean.getRemainingHeartbeats
    Lean.logInfo m!"FEIT_TYPEC_V11_HB_AFTER_R35 remaining_user={remaining / 1000}"

end Feit.EvenSymplecticNormalizedNormalComparisonR66
