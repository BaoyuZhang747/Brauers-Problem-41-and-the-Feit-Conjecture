import Feit.ClassicalConcreteGeometricInductionR8
import Feit.ClassicalConcreteSeriesTransportR8
import Feit.ClassicalDLOriginalSelectionR7

/-! A single selected character on the actual Cp-image lower group, with
signed induction on its constructed Lang geometry, field containment,
uniqueness and the literal every-algebra SL normalizer criterion. The
target datum's pre-existing weight subgroup is never substituted for this
image. All old series, compact-support and quotient inputs remain explicit. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.ClassicalConcreteGeometricSelectionR8
open Matrix MatrixPermutationConjugationR3 StandardUnitaryMatrixActionsR7
open FiniteFieldFixedMatricesR3 ClassicalBlockRationalDLInterfaceR7
open ClassicalConcreteTorusEquivalenceR8 SpecialLinearWeightBlocksR6
open ClassicalBlockDLEquivarianceInterfaceR7 ClassicalBlockDLCovarianceInterfaceR7
open ClassicalRationalSeriesConjugacyInterfaceR7 ClassicalCompactSupportInterfaceR8
open ClassicalToralDualityEvaluationInterfaceR7 ClassicalConcreteToralNaturalityR8
open VirtualFiberProduct
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (D : BlockDatum F L) (p : Equiv.Perm (Fin D.n)) (w : Fin D.n → ℤ)
  (hw : ∀i j,w (p i)=w (p j) ↔ w i=w j)
  (C : GeneralLinearGroup (Fin D.n) L)
  (hC : permutationUnit L D.permutation*matrixAction L (qFrobeniusEquiv F L) D.graph C=
    C*permutationUnit L p)
local notation "Ds" => ClassicalBlockConcreteDatumR7.blockDatum F L D.n D.positive p D.graph w hw
local notation "N" => rationalGroup F L D false
local notation "M" => ClassicalConcreteLowerImageR8.image F L D p w hw C hC
local notation "eN" => primalEquiv F L D p w hw C hC
local notation "eM" => ClassicalConcreteLowerImageR8.imageEquiv F L D p w hw C hC

def algebraicImage (A : Type) [CommRing A] [Algebra L A] :
    Subgroup (SpecialLinearGroup (Fin D.n) A) :=
  (specialCentralizer (Fin D.n) w A).map
    (SpecialLinearConjugateCoordinatesR7.conjugation (Fin D.n) A
      (GeneralLinearGroup.map (algebraMap L A) C)).toMonoidHom

theorem mem_algebraicImage_iff (A : Type) [CommRing A] [Algebra L A]
    (x : SpecialLinearGroup (Fin D.n) A) :
    x∈algebraicImage F L D w C A ↔
      (SpecialLinearConjugateCoordinatesR7.conjugation (Fin D.n) A
        (GeneralLinearGroup.map (algebraMap L A) C)).symm x∈specialCentralizer (Fin D.n) w A := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa only [MulEquiv.symm_apply_apply] using hy
  · intro hx
    exact ⟨_,hx,MulEquiv.apply_symm_apply _ x⟩

/-- Literal normalization of the chosen determinant-one subgroup over every
base algebra, using the target rational matrix itself. -/
def normalizes (g : N) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra L A] (x : SpecialLinearGroup (Fin D.n) A),
    x∈algebraicImage F L D w C A ↔
      ClassicalSpecialNormalizerR7.specialImage F L D g A*x*
        (ClassicalSpecialNormalizerR7.specialImage F L D g A)⁻¹∈algebraicImage F L D w C A

theorem primalEquiv_symm_val (g : N) :
    (show GeneralLinearGroup (Fin D.n) L from ((eN).symm g).val)=C⁻¹*g.val*C := by
  have h := congrArg Subtype.val ((eN).apply_symm_apply g)
  change C*(show GeneralLinearGroup (Fin D.n) L from ((eN).symm g).val)*C⁻¹=g.val at h
  calc
    (show GeneralLinearGroup (Fin D.n) L from ((eN).symm g).val)=
        C⁻¹*(C*(show GeneralLinearGroup (Fin D.n) L from ((eN).symm g).val)*C⁻¹)*C := by group
    _ = _ := by rw [h]

theorem specialImage_conjugate (g : N) (A : Type) [CommRing A] [Algebra L A] :
    (SpecialLinearConjugateCoordinatesR7.conjugation (Fin D.n) A
      (GeneralLinearGroup.map (algebraMap L A) C))
      (show SpecialLinearGroup (Fin D.n) A from
        ClassicalSpecialNormalizerR7.specialImage F L Ds ((eN).symm g) A)=
      ClassicalSpecialNormalizerR7.specialImage F L D g A := by
  apply SpecialLinearGroup.toGL_injective
  rw [SpecialLinearConjugateCoordinatesR7.conjugation_toGL,
    ClassicalSpecialNormalizerR7.specialImage_toGL,ClassicalSpecialNormalizerR7.specialImage_toGL]
  have hv := primalEquiv_symm_val F L D p w hw C hC g
  have hm := congrArg (GeneralLinearGroup.map (algebraMap L A)) hv
  simp only [map_mul,map_inv] at hm
  rw [hm]
  group

theorem normalizes_iff (g : N) :
    normalizes F L D w C g ↔
      ClassicalSpecialNormalizerR7.specialNormalizes F L Ds ((eN).symm g) := by
  constructor
  · intro h A _ _ x
    let E := SpecialLinearConjugateCoordinatesR7.conjugation (Fin D.n) A
      (GeneralLinearGroup.map (algebraMap L A) C)
    have ht := h A (E x)
    rw [←specialImage_conjugate F L D p w hw C hC g A] at ht
    change E x∈algebraicImage F L D w C A ↔
      E (ClassicalSpecialNormalizerR7.specialImage F L Ds ((eN).symm g) A)*E x*
        (E (ClassicalSpecialNormalizerR7.specialImage F L Ds ((eN).symm g) A))⁻¹∈
          algebraicImage F L D w C A at ht
    rw [←map_inv,←map_mul,←map_mul] at ht
    simpa only [mem_algebraicImage_iff,MulEquiv.symm_apply_apply] using ht
  · intro h A _ _ x
    let E := SpecialLinearConjugateCoordinatesR7.conjugation (Fin D.n) A
      (GeneralLinearGroup.map (algebraMap L A) C)
    have ht := h A (E.symm x)
    have hg : E.symm (ClassicalSpecialNormalizerR7.specialImage F L D g A)=
        ClassicalSpecialNormalizerR7.specialImage F L Ds ((eN).symm g) A := by
      rw [←specialImage_conjugate F L D p w hw C hC g A]
      exact E.symm_apply_apply _
    simpa only [mem_algebraicImage_iff,map_mul,map_inv,hg] using ht

variable (ell : ℕ) [hp : Fact ell.Prime] [hchar : CharP L ell]
  (psi : SourceFiniteFieldConventionR5.Convention L ell)
  (U : PublishedSource F L ell psi)
  (hSigned : SignedSeriesBijectionInput ell psi U)
  (hGalois : DLGaloisCommutationInput ell psi U)
  (hCovariance : DLAutomorphismCommutationInput F L ell psi U)
  (hPartition : RationalSeriesPartitionInput ell psi U)
  (hConjugacy : RationalSeriesConjugacyInput F L ell psi U)
  (hEquivariance : SeriesEquivarianceInput ell psi U)
  (hNormalizer : OrdinarySeriesNormalizerInput ell psi U)
  (hLift : PrimalRelativeNormalizerLiftInput (F:=F) (L:=L))
  (hEval : ToralDualityEvaluationInput F L ell psi U)
  (hNat : ToralColumnNaturalityInput F L ell psi U)
  (re rp : Equiv.Perm (Fin D.n))
  (he : re*D.permutation*re⁻¹=D.permutation⁻¹) (hpr : rp*p*rp⁻¹=p⁻¹)
  (r : ℕ) (hq : Nat.card F=ell^r)
  (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement L)
  (hOrbit : ReducedOrbitImmersionInputR8.Statement L)
  (cohomology : PublishedCompactSupport L ell)
  (hSupport : SupportInput cohomology) (hIso : IsomorphismTransportInput cohomology)
  (hReference : ReferenceDLCompactSupportInterfaceR8.ReferenceInductionInput F L ell psi U cohomology)
  (hCE : ConcreteSpecialLinearLangInputR8.Statement F L (Fin D.n))
local notation "Ed" => dualEquiv F L D p w hw re rp he hpr C hC
local notation "Ind" => ClassicalConcreteGeometricInductionR8.induction
  F L ell D p w hw C hC r hq hQuotient hOrbit cohomology

include hp hchar hSigned hGalois hCovariance hPartition hConjugacy hEquivariance hNormalizer hLift
  hEval hNat hSupport hIso hReference hCE in
theorem exists_beta (c : CoefficientPrime ell) (s : rationalDual F L Ds true)
    (hs : semisimple F L Ds s.val) (hCent : fullCentralizerContained F L Ds s)
    (hAlg : fullAlgebraicCentralizerContained F L Ds s) (chi : Irr N)
    (hchi : chi∈series ell psi U D false
      (Ed (lowerToUpperDual (F:=F) (L:=L) Ds s))) :
    ∃ beta : Irr M,
      pullbackIrr eM beta∈series ell psi U Ds true s ∧
      (∀g,chi g=(sign ell psi U Ds : ℂ)*Ind c beta g) ∧
      chi.field≤beta.field ∧
      (∀gamma : Irr M,pullbackIrr eM gamma∈series ell psi U Ds true s →
        (∀g,chi g=(sign ell psi U Ds : ℂ)*Ind c gamma g) →gamma=beta) ∧
      (∀g : N,normalizes F L D w C g →∀a : MulAut M,
        (∀m,(a m).val=g*m.val*g⁻¹) →(Irr.automorphism a beta=beta ↔g∈M)) := by
  have hsource := (ClassicalConcreteSeriesTransportR8.series_iff F L ell psi U hEval hNat
    D p w hw re rp he hpr C hC (lowerToUpperDual (F:=F) (L:=L) Ds s) chi).mpr hchi
  obtain ⟨beta,hbeta,heq,hfield,hunique,hnormal,_⟩ :=
    ClassicalDLOriginalSelectionR7.exists_beta F L ell psi U hSigned hGalois hCovariance
      hPartition hConjugacy hEquivariance hNormalizer hLift Ds N M eN eM
      (fun x => ClassicalConcreteLowerImageR8.inclusion_square F L D p w hw C hC x)
      s hs hCent hAlg chi hsource
  have hInd (gamma : Irr M) (g : rationalGroup F L Ds false) :
      Ind c gamma (eN g)=(U.induction Ds (pullbackIrr eM gamma).closureValue g : ℂ) :=
    ClassicalConcreteGeometricInductionR8.induction_at F L ell D p w hw C hC r hq
      hQuotient hOrbit cohomology hSupport hIso psi U hReference hCE c gamma g
  refine ⟨beta,hbeta,?_,hfield,?_,?_⟩
  · intro g
    obtain ⟨x,rfl⟩ := (eN).surjective g
    rw [hInd]
    exact heq x
  · intro gamma hgamma hgammaeq
    apply hunique gamma hgamma
    intro g
    have hv := hgammaeq (eN g)
    rw [hInd] at hv
    exact hv
  · intro g hg a ha
    exact hnormal g ((normalizes_iff F L D p w hw C hC g).mp hg) a ha

end Feit.ClassicalConcreteGeometricSelectionR8
