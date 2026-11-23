import Feit.E7MixedOriginalFieldBoundR50
import Feit.E7OrderSixOriginalMixedUpperR49

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj IsMulCommutative
namespace Feit.E7OrderSixOriginalMixedDerivedR50
open EndomorphismFixedPeriodR11 E7MixedOriginalPrimeLeviR49
open E7MixedOriginalFiniteLangR49 E7MixedQuotientCocycleR48
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open E7MixedOriginalNormalCoordinatesR49 E7MixedOriginalAmbientCoordinatesR49
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8

/-! The original nine singleton packet feeds the SAME original derived-group
mixed construction. Characters, their upper extension and quotient sign are
constructed from the actual packet supplier; the parent twelfth bound feeds
the weaker construction field interface. No exact sqrt(3) equality is claimed.
The final universal-cover/full-Aut(N) transport remains a separate connection. -/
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
open E7OrderSixOriginalAllPairedR48 E7OrderSixOriginalLabelsR48
open E7OrderSixOriginalCensusR48 E7A7OriginalFamilyR44
open E7OrderSixMovedScalarR48 E7D4OriginalSelectedJordanR45
open NumberField CyclicSemidirectDetectorGeometry SourceCyclicConductorR2
variable {N : Type} [Group N] [Fintype N]
  (zN : Subgroup.center N) (hzN : zN≠1)
  (P : SignedSource N zN FactorFixedLabel component)
  (htOne : P.family.jdT=1)

variable (hscalar : Function.Surjective P.scalar)
  (hy6 : P.family.jdY^6=P.family.jdIota (-1))
  (oppositionWeyl : SingleIndex → ℕ → P.family.jdW)
  (hOpposition : ∀ i : SingleIndex, ∀ m, (2*m+1).Coprime 12 → ∀ v,
    P.family.jdJ.projection
      (P.family.jdJ.conjugationLabel ((P.family.jdIota P.family.jdT * P.family.jdY)^(2*m+1))
        (selectedOpposition P.family.jdU0 (2*m+1)) (singleLabel i)) v=
      P.family.jdJ.projection (singleLabel i)
        (oppositionWeyl i m*v*(oppositionWeyl i m)⁻¹))
  (xi : cyclotomicClosure) (hxi : IsPrimitiveRoot xi 12)
  (hExponent : ∀ gamma : Gamma, gamma xi=xi^(2*P.family.jdJ.oddExponent gamma+1))
  (hconjugation : (2*P.family.jdJ.oddExponent closureConjugation+1)%12=11)

variable
  (hPp : P.family.p=p)
  (pi : P.family.jdH →* (fixed sigma r)) (hpi : Function.Surjective pi)
  (hpiCenter : pi.ker≤Subgroup.center P.family.jdH)
  (cover : N →* (commutator (fixed sigma r))) (hcover : Function.Surjective cover)
  (hcoverCenter : cover.ker≤Subgroup.center N)
  (hsquare : ∀ n : N, (cover n : (fixed sigma r))=pi (P.family.jdEmbedding n : P.family.jdH))
  (hD : BrauerRealisationInput (fixed sigma r))
variable (fieldWeyl : SingleIndex → P.family.jdW)
  (hFieldProjection : ∀ i : SingleIndex, ∀ v,
    P.family.jdJ.projection (P.family.jdFieldLabel (singleLabel i)) v=
      P.family.jdJ.projection (singleLabel i) (fieldWeyl i*v*(fieldWeyl i)⁻¹))
  (hFieldD : ∀ h, pi (P.family.jdFieldH h)=(automorphism sigma r hr) (pi h))
  (hFieldS : ∀ n : N, cover (P.family.phi n)=(E7MixedOriginalCanonicalActorR50.phiS (automorphism sigma r hr)) (cover n))

variable (hm : Odd m)
  (hA : BrauerRealisationInput (Ambient (E7MixedOriginalCanonicalActorR50.phiS (automorphism sigma r hr))))
  (hN : BrauerRealisationInput (normal (E7MixedOriginalCanonicalActorR50.phiS (automorphism sigma r hr))))
  (hB : BrauerRealisationInput (overgroup (normal (E7MixedOriginalCanonicalActorR50.phiS (automorphism sigma r hr))) (generatorElement (E7MixedOriginalCanonicalActorR50.phiS (automorphism sigma r hr))) (2^a)))
  (residue : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
  (hpublished : ∀ (ell : ℕ) (hell : ell.Prime), ell≠2 → ¬ ell∣3*P.family.p →
    letI : Fact ell.Prime := ⟨hell⟩
    (residue ell hell).SerreLatticeIndependenceInput ∧
      (residue ell hell).NavarroStableTraceInput (normal (E7MixedOriginalCanonicalActorR50.phiS (automorphism sigma r hr))))
  (hsets : ∀ rho ∈ P.single, ∀ rhoS : OrdinaryIrreducibleCharacter (commutator (fixed sigma r)),
    (∀ n : N, rhoS.character (cover n)=rho n) →
    ∀ (ell : ℕ) (hell : ell.Prime), ell≠2 → ¬ ell∣3*P.family.p →
      letI : Fact ell.Prime := ⟨hell⟩
      Nonempty (BlockBasisAt (normal (E7MixedOriginalCanonicalActorR50.phiS (automorphism sigma r hr))) (complement (generatorElement (E7MixedOriginalCanonicalActorR50.phiS (automorphism sigma r hr))) m)
        (normalCharacter (E7MixedOriginalCanonicalActorR50.phiS (automorphism sigma r hr)) (Irr.ofOrdinary rhoS)) ell (residue ell hell)))

include hprime hcentral hC hstable htheta hcenterOrder hcenter hsmall hforward
  hLangStatement hDomain hgate hnonabelian hfaithful hres hfvalue hdgen hdeltaOrder
  hdeltaFrob hzN htOne hscalar hy6 hOpposition hxi hExponent hconjugation hPp
  hpi hpiCenter hcover hcoverCenter hsquare hD hFieldProjection hFieldD hFieldS
  hm hA hN hB hpublished hsets in
 theorem original_mixed_nine_on_derived :
    Nat.card P.single=9 ∧ ∀ rho∈P.single,
      ∃ rhoS : OrdinaryIrreducibleCharacter (commutator (fixed sigma r)),
        (∀ n : N, rhoS.character (cover n)=rho n) ∧
        let alpha := E7MixedUpperLinearizationR49.finiteCocycle (normalFinite sigma r hr horder eD) r hf (modelFinite sigma r hr horder eD)
        (¬ ∃ W : OrdinaryIrreducibleCharacter (((fixed sigma r) ⋊[(E7MixedOriginalAmbientCoordinatesR49.action (automorphism sigma r hr) r horder)] Cf r)),
          ∀ n : (commutator (fixed sigma r)), W.character (SemidirectProduct.inl (n : (fixed sigma r)))=rhoS.character n) ∧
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
              (originalNormalCharacter (commutator (fixed sigma r)) r (E7MixedOriginalAmbientCoordinatesR49.action (automorphism sigma r hr) r horder) (normalFinite sigma r hr horder eD) (E7MixedOriginalQuotientModelR49.quotientMap_kernel (commutator (fixed sigma r)) eD r (E7MixedOriginalAmbientCoordinatesR49.action (automorphism sigma r hr) r horder) ((fun z : Cf r => E7MixedOriginalFiniteLangR49.derived_stable ((E7MixedOriginalAmbientCoordinatesR49.action (automorphism sigma r hr) r horder) z)))) rhoS))
            (conjugationImage (CentralCocycleExtension.normal (normalFinite sigma r hr horder eD) alpha))) ∧
          ((conjugationImage (CentralCocycleExtension.normal (normalFinite sigma r hr horder eD) alpha)).map
            (MulAut.congr (CentralCocycleExtension.normalEquiv (normalFinite sigma r hr horder eD) alpha).symm).toMonoidHom).map
              (MulAut.congr (originalNormalEquiv (commutator (fixed sigma r)) r (E7MixedOriginalAmbientCoordinatesR49.action (automorphism sigma r hr) r horder) (normalFinite sigma r hr horder eD) (E7MixedOriginalQuotientModelR49.quotientMap_kernel (commutator (fixed sigma r)) eD r (E7MixedOriginalAmbientCoordinatesR49.action (automorphism sigma r hr) r horder) ((fun z : Cf r => E7MixedOriginalFiniteLangR49.derived_stable ((E7MixedOriginalAmbientCoordinatesR49.action (automorphism sigma r hr) r horder) z))))).symm).toMonoidHom=
                originalImage (commutator (fixed sigma r)) r (E7MixedOriginalAmbientCoordinatesR49.action (automorphism sigma r hr) r horder) (normalFinite sigma r hr horder eD) (E7MixedOriginalQuotientModelR49.quotientMap_kernel (commutator (fixed sigma r)) eD r (E7MixedOriginalAmbientCoordinatesR49.action (automorphism sigma r hr) r horder) ((fun z : Cf r => E7MixedOriginalFiniteLangR49.derived_stable ((E7MixedOriginalAmbientCoordinatesR49.action (automorphism sigma r hr) r horder) z)))) := by
  classical
  letI : Fintype (fixed sigma r) := Fintype.ofFinite _
  letI : IsCyclic ((fixed sigma r)⧸commutator (fixed sigma r)) :=
    isCyclic_of_injective eD.toMonoidHom eD.injective
  have hfaithfulOriginal :=
    (MulAut.congr (originalNormalEquiv (commutator (fixed sigma r)) r (E7MixedOriginalAmbientCoordinatesR49.action (automorphism sigma r hr) r horder) (normalFinite sigma r hr horder eD) (E7MixedOriginalQuotientModelR49.quotientMap_kernel (commutator (fixed sigma r)) eD r (E7MixedOriginalAmbientCoordinatesR49.action (automorphism sigma r hr) r horder) ((fun z : Cf r => E7MixedOriginalFiniteLangR49.derived_stable ((E7MixedOriginalAmbientCoordinatesR49.action (automorphism sigma r hr) r horder) z))))).symm).injective.comp hfaithful
  have hphiOrder : orderOf (E7MixedOriginalCanonicalActorR50.phiS (automorphism sigma r hr))=r :=
    E7MixedOriginalCanonicalActorR50.original_restricted_order (automorphism sigma r hr) r horder (normalFinite sigma r hr horder eD) (E7MixedOriginalQuotientModelR49.quotientMap_kernel (commutator (fixed sigma r)) eD r (E7MixedOriginalAmbientCoordinatesR49.action (automorphism sigma r hr) r horder) ((fun z : Cf r => E7MixedOriginalFiniteLangR49.derived_stable ((E7MixedOriginalAmbientCoordinatesR49.action (automorphism sigma r hr) r horder) z)))) hfaithfulOriginal

  have hindex : Nat.card ((fixed sigma r)⧸commutator (fixed sigma r))=2 := by
    rw [Nat.card_congr eD.toEquiv]
    simp [C2,Nat.card_eq_fintype_card]
  obtain ⟨hcount,hdata⟩ :=
    E7OrderSixOriginalMixedUpperR49.original_mixed_nine_upper_and_twist
      zN hzN P htOne hscalar hy6 oppositionWeyl hOpposition xi hxi hExponent hconjugation
      pi hpi hpiCenter (commutator (fixed sigma r)) cover hcover hcoverCenter hsquare hindex hD
      fieldWeyl hFieldProjection (automorphism sigma r hr)
      (E7MixedOriginalCanonicalActorR50.phiS (automorphism sigma r hr)) hFieldD hFieldS
      a m (hphiOrder.trans hfvalue) hm hA hN hB residue hpublished hsets
      (by simpa only [hPp] using hres)
  refine ⟨hcount,?_⟩
  intro rho hrho
  obtain ⟨i,rhoS,chiD,hcoverTrace,_hQ,_hInv,_hParent,hDS,_hReal,hTwelve,_hDegree,
    Xupper,hMiddle,hXField,_hConductor,_hTrace,_hNot,lambda,hLambda,hLambdaS,
    _hSquare,_hLambdaInv,hExchange,_hReverse⟩ := hdata rho hrho
  let lambdaQ : (fixed sigma r)⧸commutator (fixed sigma r)→*ℂˣ :=
    QuotientGroup.lift (commutator (fixed sigma r)) lambda
      (fun s hs => hLambdaS ⟨s,hs⟩)
  have hLambdaQ : lambdaQ≠1 := by
    intro he
    apply hLambda
    apply MonoidHom.ext
    intro d
    have hh := DFunLike.congr_fun he (QuotientGroup.mk' (commutator (fixed sigma r)) d)
    change lambda d=1 at hh
    exact hh
  have hExchangeQ (d : fixed sigma r) :
      chiD.character ((automorphism sigma r hr) d)=
        (lambdaQ (QuotientGroup.mk' (commutator (fixed sigma r)) d) : ℂ)*chiD.character d := by
    change chiD.character ((automorphism sigma r hr) d)=
      (lambda d : ℂ)*chiD.character d
    exact hExchange d
  have hChiK : (Irr.ofOrdinary chiD).field≤cyclotomicField (E7MixedOriginalIndexR49.index p*p) :=
    E7MixedOriginalFieldPhaseR50.twelfth_field_le_construction p (Irr.ofOrdinary chiD) hTwelve
  have hXK : Xupper.val.field≤cyclotomicField (24*2^a*p) := by
    simpa only [hPp] using hXField
  refine ⟨rhoS,hcoverTrace,?_⟩
  exact E7MixedOriginalFieldBoundR50.original_mixed_of_field_bound
    iota hiota sigma r hr hprime C T0 hT hcentral hC hstable theta htheta horder eD
    T6 z sixth hcenterOrder hcenter hsmall G sigmaC eC hforward hLangStatement hDomain
    hgate hnonabelian hfaithful p hp hres hFp hEp a m hf hfvalue delta hdgen hdeltaOrder hdeltaFrob
    rhoS chiD hDS Xupper lambdaQ hLambdaQ hExchangeQ hD hA hChiK hXK hMiddle

set_option pp.maxSteps 20000 in
#check original_mixed_nine_on_derived
end Feit.E7OrderSixOriginalMixedDerivedR50
