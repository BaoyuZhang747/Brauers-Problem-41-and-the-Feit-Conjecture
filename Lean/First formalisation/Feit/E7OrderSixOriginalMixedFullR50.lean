import Feit.E7OrderSixOriginalMixedDerivedR50
import Feit.E7MixedOriginalFullImageR50
import Feit.E7MixedOriginalFullCoverR50

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj IsMulCommutative
namespace Feit.E7OrderSixOriginalMixedFullR50
open EndomorphismFixedPeriodR11 E7MixedOriginalPrimeLeviR49
open E7MixedOriginalFiniteLangR49 E7MixedQuotientCocycleR48
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open E7MixedOriginalNormalCoordinatesR49 E7MixedOriginalAmbientCoordinatesR49
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8

/-! The same original nine characters receive the full natural-actor relation
through their actual universal cover. The original packet constructs the derived
pair; literal positive field/diagonal actions and the published automorphism
normal form construct its full image. No matched pair or full-image outcome
is supplied. Exact Q(sqrt(3)) identification remains a separate claim. -/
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

variable
  (Ccover : UniversalPerfectCentralCover N (commutator (fixed sigma r)))
  (hCcover : Ccover.projection=cover)
  (hScenter : Subgroup.center (commutator (fixed sigma r))=⊥)
  (deltaS : MulAut (commutator (fixed sigma r)))
  (diagonalD : fixed sigma r)
  (hDiagonal : ∀ s : commutator (fixed sigma r),
    diagonalD*(s : fixed sigma r)*diagonalD⁻¹=(deltaS s : fixed sigma r))
  (hform : B3PairedStabilizerR44.InnerFieldDiagonalNormalForm
    (E7MixedOriginalCanonicalActorR50.phiS (automorphism sigma r hr)) deltaS)

include hiota hp hFp hEp hf hprime hcentral hC hstable htheta hcenterOrder hcenter hsmall hforward
  hLangStatement hDomain hgate hnonabelian hfaithful hres hfvalue hdgen hdeltaOrder
  hdeltaFrob hzN htOne hscalar hy6 hOpposition hxi hExponent hconjugation hPp
  hpi hpiCenter hcover hcoverCenter hsquare hD hFieldProjection hFieldD hFieldS
  hm hA hN hB hpublished hsets hCcover hScenter hDiagonal hform in
 theorem original_mixed_nine_full :
    Nat.card P.single=9 ∧ ∀ rho∈P.single,
      Nonempty (CyclotomicMatchedPairRealization N rho.realization
        rho.realization.automorphismStabilizer) := by
  classical
  letI : Fintype (commutator (fixed sigma r)) := Fintype.ofFinite _
  obtain ⟨hcount,hdata⟩ :=
    E7OrderSixOriginalMixedDerivedR50.original_mixed_nine_on_derived
      iota hiota sigma r hr hprime C T0 hT hcentral hC hstable theta htheta horder eD
      T6 z sixth hcenterOrder hcenter hsmall G sigmaC eC hforward hLangStatement hDomain
      hgate hnonabelian hfaithful p hp hres hFp hEp a m hf hfvalue delta hdgen hdeltaOrder hdeltaFrob
      zN hzN P htOne hscalar hy6 oppositionWeyl hOpposition xi hxi hExponent hconjugation
      hPp pi hpi hpiCenter cover hcover hcoverCenter hsquare hD fieldWeyl hFieldProjection
      hFieldD hFieldS hm hA hN hB residue hpublished hsets
  refine ⟨hcount,?_⟩
  intro rho hrho
  obtain ⟨rhoS,hcoverTrace,_hnonextend,d,_hd,j,b,hLang,_hb,⟨Q⟩,himage⟩ := hdata rho hrho
  let S := commutator (fixed sigma r)
  let act := E7MixedOriginalAmbientCoordinatesR49.action (automorphism sigma r hr) r horder
  let NF := normalFinite sigma r hr horder eD
  have hNF : NF=S.map (SemidirectProduct.inl : fixed sigma r →* (fixed sigma r) ⋊[act] Cf r) :=
    E7MixedOriginalQuotientModelR49.quotientMap_kernel S eD r act
      (fun z : Cf r => E7MixedOriginalFiniteLangR49.derived_stable (act z))
  let alpha := E7MixedUpperLinearizationR49.finiteCocycle NF r hf
    (modelFinite sigma r hr horder eD)
  let spin := (originalNormalEquiv S r act NF hNF).trans
    (CentralCocycleExtension.normalEquiv NF alpha)
  have htopBase : originalImage S r act NF hNF=⊤ :=
    E7MixedOriginalFullImageR50.original_image_top S r act NF hNF
      (E7MixedOriginalCanonicalActorR50.phiS (automorphism sigma r hr)) deltaS hform
      (Multiplicative.ofAdd (1 : ZMod r)) diagonalD
      (E7MixedOriginalCanonicalActorR50.original_generator_square (automorphism sigma r hr) r horder)
      hDiagonal
  have htop : (conjugationImage (CentralCocycleExtension.normal NF alpha)).map
      (MulAut.congr spin.symm).toMonoidHom=⊤ := by
    have hh := himage.trans htopBase
    rw [Subgroup.map_map] at hh
    change (conjugationImage (CentralCocycleExtension.normal NF alpha)).map
      (MulAut.congr spin.symm).toMonoidHom=⊤ at hh
    exact hh
  have htrace (s : S) :
      (CocycleCoverGeometryR2.normalCharacter NF alpha
        (originalNormalCharacter S r act NF hNF rhoS)).character (spin s)=rhoS.character s := by
    change rhoS.character (spin.symm (spin s))=rhoS.character s
    exact congrArg rhoS.character (spin.symm_apply_apply s)
  have hcoverTrace' (n : N) : rho.realization.character n=rhoS.character (Ccover.projection n) := by
    rw [hCcover, Irr.realization_character]
    exact (hcoverTrace n).symm
  exact ⟨E7MixedOriginalFullCoverR50.original_full_cover spin Ccover Q rhoS rho.realization
    htrace hcoverTrace' hScenter htop⟩

set_option pp.maxSteps 20000 in
#check original_mixed_nine_full
end Feit.E7OrderSixOriginalMixedFullR50
