import Feit.E7MixedOriginalFiniteMatchedR50
import Feit.E7MixedOriginalCanonicalActorR50
import Feit.E7MixedOriginalLangWitnessR50
import Feit.E7MixedOriginalPrimeSeparationR50
import Feit.E7MixedOriginalFieldPhaseR50
import Feit.E7MixedGivenNonextensionR49

/-! Additive original mixed-E7 assembly with the precise construction-field
bound on the SAME given chi. The actual original geometry and one given
rho/chi/X are unchanged. The existing finite carrier/upper/lower/return proofs
are reused; the additive phase supplier accepts the weaker field input.
This interface does not infer the manuscript's displayed exact sqrt(3) field
from a twelfth bound. The already checked exact-field proposition is retained. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj IsMulCommutative
namespace Feit.E7MixedOriginalFieldBoundR50
open EndomorphismFixedPeriodR11 E7MixedOriginalPrimeLeviR49
open E7MixedOriginalFiniteLangR49 E7MixedQuotientCocycleR48
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open E7MixedOriginalNormalCoordinatesR49 E7MixedOriginalAmbientCoordinatesR49
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8

variable {F E L X R : Type} [Field F] [Fintype F] [Field E] [Finite E]
  [Algebra F E] [Field L] [Algebra F L] [IsAlgClosed L] [Group X] [Group R]
  (iota : E7MixedOriginalPrimeLeviR49.Levi F →* X) (hiota : Function.Injective iota)
  (sigma : X →* X) (r : ℕ) (hr : 0<r) [NeZero r] [Finite (fixed sigma r)]
  (hprime : ∀ x, sigma (iota x)=iota x)
  (C T0 : Subgroup X) [IsMulCommutative T0]
  (hT : T0≤fixed sigma r)
  (hcentral : ∀ c : C, ∀ t : T0, Commute (c : X) (t : X))
  (hC : iota.range≤C) (hstable : ∀ c : C, sigma (c : X)∈C)
  (theta : MulAut T0) (htheta : ∀ t : T0, (theta t : X)=sigma (t : X))
  (horder : orderOf (automorphism sigma r hr)=r)
local instance : Finite (((fixed sigma r) ⋊[(E7MixedOriginalAmbientCoordinatesR49.action (automorphism sigma r hr) r horder)] Cf r)) :=
  Finite.of_equiv ((fixed sigma r) × Cf r) SemidirectProduct.equivProd.symm
variable (eD : (fixed sigma r)⧸(commutator (fixed sigma r)) ≃* C2)

variable
  (T6 : Subgroup C) (z : T6) (sixth : T6→*R)
  (hcenterOrder : orderOf (sixth z)=3)
  (hcenter : ∀ x : C, x∈Subgroup.center C → ∃ n : Fin 3, x=z.val^n.val)
  (hsmall : ∀ x : T6, x.val∈iota.range.subgroupOf C → sixth x=1)
variable
  (G : Grp (Over (Spec (CommRingCat.of L)))) (sigmaC : End G)
  (eC : (base L ⟶ G.X) ≃* C)
  (hforward : ∀ x, (eC (pointEnd L sigmaC x) : X)=sigma (eC x))
  (hLangStatement : FiniteModelSteinbergGeneralR11.LangStatement)
  (hDomain : FiniteModelSteinbergR11.Domain F L G sigmaC)
variable
  [Group.IsPerfect ↥(C⊓fixed sigma r : Subgroup X)]
  (hgate : (commutator (fixed sigma r))⊔(Subgroup.inclusion hT).range=⊤)
  (hnonabelian : ¬IsMulCommutative (E7DiagonalE6DerivedR44.derived sigma r hr))
variable
  (hfaithful : Function.Injective (conjugationAction (normalFinite sigma r hr horder eD)))
variable
  (p : ℕ) [CharP F p] (hp : p.Prime) (hres : p%12=5 ∨ p%12=7)
  (hFp : Nat.card F=p) (hEp : Nat.card E=p^2)
variable
  (a m : ℕ) (hf : 2∣r) (hfvalue : r=2^a*m)
  (delta : T0) (hdgen : ∀ t : T0, t∈Subgroup.zpowers delta)
  (hdeltaOrder : orderOf delta=p^r-1)
  (hdeltaFrob : sigma (delta : X)=(delta : X)^p)
variable
  (rho : OrdinaryIrreducibleCharacter (commutator (fixed sigma r)))
  (chi : OrdinaryIrreducibleCharacter (fixed sigma r))
  (hchi : ∀ n : (commutator (fixed sigma r)), chi.character (n : (fixed sigma r))=rho.character n)
variable
  (Xupper : CharacterExtensions (normal (E7MixedOriginalCanonicalActorR50.phiS (automorphism sigma r hr))) (normalCharacter (E7MixedOriginalCanonicalActorR50.phiS (automorphism sigma r hr)) (Irr.ofOrdinary rho)))
  (lambda : (fixed sigma r)⧸(commutator (fixed sigma r))→*ℂˣ) (hlambda : lambda≠1)
  (hexchange : ∀ x : (fixed sigma r),
    chi.character ((automorphism sigma r hr) x)=(lambda (QuotientGroup.mk' (commutator (fixed sigma r)) x) : ℂ)*chi.character x)
variable
  (hD : BrauerRealisationInput (fixed sigma r)) (hA : BrauerRealisationInput (Ambient (E7MixedOriginalCanonicalActorR50.phiS (automorphism sigma r hr))))
variable
  (hchiField : (Irr.ofOrdinary chi).field≤cyclotomicField (E7MixedOriginalIndexR49.index p*p))
  (hXField : Xupper.val.field≤cyclotomicField (24*2^a*p))
  (hmiddle : ∀ b : (normal (E7MixedOriginalCanonicalActorR50.phiS (automorphism sigma r hr))⊔Subgroup.zpowers
    ((generatorElement (E7MixedOriginalCanonicalActorR50.phiS (automorphism sigma r hr)))^(2^a)) : Subgroup (Ambient (E7MixedOriginalCanonicalActorR50.phiS (automorphism sigma r hr)))),
    Xupper (b : Ambient (E7MixedOriginalCanonicalActorR50.phiS (automorphism sigma r hr)))∈(⊥ : IntermediateField ℚ ℂ))

include hprime hcentral hC hstable htheta hcenterOrder hcenter hsmall hforward
  hLangStatement hDomain hgate hnonabelian hfaithful hres hfvalue hdgen hdeltaOrder
  hdeltaFrob hchi hlambda hexchange hD hA hchiField hXField hmiddle in
theorem original_mixed_of_field_bound :
    let alpha := E7MixedUpperLinearizationR49.finiteCocycle (normalFinite sigma r hr horder eD) r hf (modelFinite sigma r hr horder eD)
    (¬ ∃ W : OrdinaryIrreducibleCharacter (((fixed sigma r) ⋊[(E7MixedOriginalAmbientCoordinatesR49.action (automorphism sigma r hr) r horder)] Cf r)),
      ∀ n : (commutator (fixed sigma r)), W.character (SemidirectProduct.inl (n : (fixed sigma r)))=rho.character n) ∧
    ∃ d : Eˣ, orderOf d=E7MixedOriginalIndexR49.index p ∧
    ∃ j : Fin (2^a), ∃ b : X,
    ∃ hLang : b⁻¹*sigma^[r] b=
      (((E7MixedOriginalPrimeLeviR49.c iota hiota (FiniteFieldMatrixCarrier.quadraticBasis p hp hFp hEp) d)^(m*j.val) :
        E7MixedOriginalPrimeLeviR49.lower iota (FiniteFieldMatrixCarrier.quadraticBasis p hp hFp hEp) d) : X)⁻¹,
      b∈C ∧
      Nonempty (CyclotomicMatchedPairData
        (CentralCocycleExtension.normal (normalFinite sigma r hr horder eD) alpha)
        (CentralCocycleExtension.lower (normalFinite sigma r hr horder eD) alpha
          (carrierFinite iota hiota (FiniteFieldMatrixCarrier.quadraticBasis p hp hFp hEp) d sigma r hr hprime m j.val b hLang T0 hT horder))
        (CocycleCoverGeometryR2.normalCharacter (normalFinite sigma r hr horder eD) alpha
          (originalNormalCharacter (commutator (fixed sigma r)) r (E7MixedOriginalAmbientCoordinatesR49.action (automorphism sigma r hr) r horder) (normalFinite sigma r hr horder eD) (E7MixedOriginalQuotientModelR49.quotientMap_kernel (commutator (fixed sigma r)) eD r (E7MixedOriginalAmbientCoordinatesR49.action (automorphism sigma r hr) r horder) ((fun z : Cf r => E7MixedOriginalFiniteLangR49.derived_stable ((E7MixedOriginalAmbientCoordinatesR49.action (automorphism sigma r hr) r horder) z)))) rho))
        (conjugationImage (CentralCocycleExtension.normal (normalFinite sigma r hr horder eD) alpha))) ∧
      ((conjugationImage (CentralCocycleExtension.normal (normalFinite sigma r hr horder eD) alpha)).map
        (MulAut.congr (CentralCocycleExtension.normalEquiv (normalFinite sigma r hr horder eD) alpha).symm).toMonoidHom).map
          (MulAut.congr (originalNormalEquiv (commutator (fixed sigma r)) r (E7MixedOriginalAmbientCoordinatesR49.action (automorphism sigma r hr) r horder) (normalFinite sigma r hr horder eD) (E7MixedOriginalQuotientModelR49.quotientMap_kernel (commutator (fixed sigma r)) eD r (E7MixedOriginalAmbientCoordinatesR49.action (automorphism sigma r hr) r horder) ((fun z : Cf r => E7MixedOriginalFiniteLangR49.derived_stable ((E7MixedOriginalAmbientCoordinatesR49.action (automorphism sigma r hr) r horder) z))))).symm).toMonoidHom=
            originalImage (commutator (fixed sigma r)) r (E7MixedOriginalAmbientCoordinatesR49.action (automorphism sigma r hr) r horder) (normalFinite sigma r hr horder eD) (E7MixedOriginalQuotientModelR49.quotientMap_kernel (commutator (fixed sigma r)) eD r (E7MixedOriginalAmbientCoordinatesR49.action (automorphism sigma r hr) r horder) ((fun z : Cf r => E7MixedOriginalFiniteLangR49.derived_stable ((E7MixedOriginalAmbientCoordinatesR49.action (automorphism sigma r hr) r horder) z)))) := by
  classical
  letI : Fintype (fixed sigma r) := Fintype.ofFinite _
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : NeZero (E7MixedOriginalIndexR49.index p) :=
    ⟨Nat.ne_of_gt (E7MixedOriginalIndexR49.index_positive p hp.one_lt)⟩
  have hphi := E7MixedOriginalCanonicalActorR50.original_generator_square (automorphism sigma r hr) r horder
  have hfaithfulOriginal :=
    (MulAut.congr (originalNormalEquiv (commutator (fixed sigma r)) r (E7MixedOriginalAmbientCoordinatesR49.action (automorphism sigma r hr) r horder) (normalFinite sigma r hr horder eD) (E7MixedOriginalQuotientModelR49.quotientMap_kernel (commutator (fixed sigma r)) eD r (E7MixedOriginalAmbientCoordinatesR49.action (automorphism sigma r hr) r horder) ((fun z : Cf r => E7MixedOriginalFiniteLangR49.derived_stable ((E7MixedOriginalAmbientCoordinatesR49.action (automorphism sigma r hr) r horder) z))))).symm).injective.comp hfaithful
  have hphiOrder : orderOf (E7MixedOriginalCanonicalActorR50.phiS (automorphism sigma r hr))=r :=
    E7MixedOriginalCanonicalActorR50.original_restricted_order (automorphism sigma r hr) r horder (normalFinite sigma r hr horder eD) (E7MixedOriginalQuotientModelR49.quotientMap_kernel (commutator (fixed sigma r)) eD r (E7MixedOriginalAmbientCoordinatesR49.action (automorphism sigma r hr) r horder) ((fun z : Cf r => E7MixedOriginalFiniteLangR49.derived_stable ((E7MixedOriginalAmbientCoordinatesR49.action (automorphism sigma r hr) r horder) z)))) hfaithfulOriginal
  have hexchangeAct (x : (fixed sigma r)) :
      chi.character ((E7MixedOriginalAmbientCoordinatesR49.action (automorphism sigma r hr) r horder) (E7MixedUpperProjectiveR49.fieldGenerator r) x)=
        (lambda (QuotientGroup.mk' (commutator (fixed sigma r)) x) : ℂ)*chi.character x := by
    simpa only [E7MixedUpperProjectiveR49.fieldGenerator, action_generator] using hexchange x
  have hindex : Nat.card ((fixed sigma r)⧸(commutator (fixed sigma r)))=2 := by
    rw [Nat.card_congr eD.toEquiv]
    simp [C2,Nat.card_eq_fintype_card]
  have hno := E7MixedGivenNonextensionR49.given_parent_no_ambient_extension
    (commutator (fixed sigma r)) hindex ((E7MixedOriginalAmbientCoordinatesR49.action (automorphism sigma r hr) r horder) (E7MixedUpperProjectiveR49.fieldGenerator r)) (E7MixedOriginalCanonicalActorR50.phiS (automorphism sigma r hr)) hphi
    rho chi hchi lambda hlambda hexchangeAct
    (SemidirectProduct.inl : (fixed sigma r)→*(((fixed sigma r) ⋊[(E7MixedOriginalAmbientCoordinatesR49.action (automorphism sigma r hr) r horder)] Cf r)))
    (SemidirectProduct.inr (E7MixedUpperProjectiveR49.fieldGenerator r))
    (fun x => by simpa only [map_inv] using
      (SemidirectProduct.inl_aut (φ:=(E7MixedOriginalAmbientCoordinatesR49.action (automorphism sigma r hr) r horder)) (E7MixedUpperProjectiveR49.fieldGenerator r) x))
  refine ⟨hno,?_⟩
  obtain ⟨d,hd,_⟩ := E7MixedOriginalPrimeLeviR49.exists_original_line
    iota hiota p hp hres hFp hEp
  have hbase := E7MixedOriginalPrimeSeparationR50.original_lower_torus_disjoint
    iota C T0 hC T6 z sixth hcenterOrder hcenter hsmall hcentral (FiniteFieldMatrixCarrier.quadraticBasis p hp hFp hEp) d
  obtain ⟨hchiK,_hrhoK,_hXK,hparentK,j,hreturn⟩ :=
    E7MixedOriginalFieldPhaseR50.exists_original_phase_of_field_bound p a r m hp hres
      (Irr.ofOrdinary chi) (Irr.ofOrdinary rho) (E7MixedOriginalCanonicalActorR50.phiS (automorphism sigma r hr)) Xupper hA
      (fun n : (commutator (fixed sigma r)) => (n : (fixed sigma r))) hchiField hchi hXField hmiddle hphiOrder hfvalue
  obtain ⟨b,hb,hLang⟩ := E7MixedOriginalLangWitnessR50.exists_for_original_c
    F L G sigmaC C eC sigma hforward iota hiota hC (FiniteFieldMatrixCarrier.quadraticBasis p hp hFp hEp) d
    hLangStatement hDomain r hr m j.val
  have hmatched := E7MixedOriginalFiniteMatchedR50.original_finite_matched
    iota hiota (FiniteFieldMatrixCarrier.quadraticBasis p hp hFp hEp) d sigma r hr hprime m j.val b hLang C T0 hT hcentral hC hb hbase
    hstable theta htheta horder eD hgate hnonabelian p hp hres hd a j.isLt hf hfvalue
    delta hdgen hdeltaOrder hdeltaFrob rho chi hchi (E7MixedOriginalCanonicalActorR50.phiS (automorphism sigma r hr)) Xupper lambda hlambda
    hphi (by rw [hphiOrder]) hexchangeAct hD hA hfaithful
    ((CyclicNormGeneratorLift.base_le a).trans (CyclicNormGeneratorLift.ambient_le a))
    hchiK hparentK hreturn
  exact ⟨d,hd,j,b,hLang,hb,hmatched.1,hmatched.2⟩

set_option pp.maxSteps 20000 in
#check original_mixed_of_field_bound
end Feit.E7MixedOriginalFieldBoundR50
