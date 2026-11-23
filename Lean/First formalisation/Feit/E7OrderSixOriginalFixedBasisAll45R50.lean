import Feit.E7OrderSixOriginalFixedCanonicalR50
import Feit.E7OrderSixFixedSourceInvarianceR50
import Feit.E7OrderSixOriginalAll45R50
import Feit.E7RationalSeriesBasicSetR44

/-! Fixed-prime original all45 with direct adjoint CE basic sets. The
same original adjoint group has connected algebraic centre; no claim is
made that its regular scalar quotient has prime-to-ell kernel. SFT series
permutation, direct CE basis and the native source-trace invariance build
hsets internally before the original canonical fixed-nine construction. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixOriginalFixedBasisAll45R50
open E7OrderSixOriginalAllPairedR48 E7OrderSixOriginalLabelsR48
open E7OrderSixOriginalCensusR48 E7A7OriginalFamilyR44
open E7OrderSixMovedScalarR48 E7D4OriginalSelectedJordanR45
open E7DiagonalPrimeLeviR44 EndomorphismFixedPeriodR11 PrimeFieldMatrixCarrier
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

variable {F0 E0 X0 : Type} [Field F0] [Field E0] [Algebra F0 E0] [Group X0]
  [Finite F0] [Finite E0] [CharP F0 P.family.p]
  (hF : Nat.card F0=P.family.p) (hE : Nat.card E0=P.family.p^2)
  (sigma : X0 →* X0) (r : ℕ) (hr : 0<r) [Finite (fixed sigma r)]
  (C0 : Subgroup X0) (iota0 : Levi F0 →* C0) (hiota : Function.Injective iota0)
  (hprime : ∀ x : Levi F0, sigma (iota0 x : X0)=iota0 x)
  (hstable : ∀ c : C0, sigma (c : X0)∈C0)
  (T0 : Subgroup X0) [IsMulCommutative T0] (hT : T0≤fixed sigma r)
  (hcentral : ∀ c : C0, ∀ t : T0, Commute (c : X0) (t : X0))
  (thetaT : MulAut T0) (htheta : ∀ t : T0, (thetaT t : X0)=sigma (t : X0))
  (hgate : commutator (fixed sigma r) ⊔ (Subgroup.inclusion hT).range=⊤)
  [Group.IsPerfect ↥(C0 ⊓ fixed sigma r : Subgroup X0)]
  (hLang : ∀ n : C0, ∃ b : C0, (b : X0)⁻¹*sigma^[r] (b : X0)=(n : X0)⁻¹)
  (horder : orderOf (automorphism sigma r hr)=r)
  (a m : ℕ) (hrange : r=2^a*m) (hm : Odd m)

local instance : Fintype (fixed sigma r) := Fintype.ofFinite _
local instance : Fintype (commutator (fixed sigma r)) := Fintype.ofFinite _
local instance : (E7DiagonalE6DerivedR44.derived sigma r hr).Normal :=
  E7FixedOriginalCoordinatesR50.derived_normal (automorphism sigma r hr)

variable
  (pi : P.family.jdH →* (fixed sigma r)) (hpi : Function.Surjective pi)
  (hpiCenter : pi.ker≤Subgroup.center P.family.jdH)
  [IsCyclic ((fixed sigma r) ⧸ commutator (fixed sigma r))]
  (cover : N →* commutator (fixed sigma r)) (hcover : Function.Surjective cover)
  (hcoverCenter : cover.ker≤Subgroup.center N)
  (hsquare : ∀ n : N, (cover n : (fixed sigma r))=pi (P.family.jdEmbedding n : P.family.jdH))
  (hindex : Nat.card ((fixed sigma r) ⧸ commutator (fixed sigma r))=2) (hBrauer : BrauerRealisationInput (fixed sigma r))

variable (fieldWeyl : SingleIndex → P.family.jdW)
  (hFieldProjection : ∀ i : SingleIndex, ∀ v,
    P.family.jdJ.projection (P.family.jdFieldLabel (singleLabel i)) v=
      P.family.jdJ.projection (singleLabel i) (fieldWeyl i*v*(fieldWeyl i)⁻¹))
  (hFieldD : ∀ h, pi (P.family.jdFieldH h)=automorphism sigma r hr (pi h))
  (hFieldS : ∀ n : N, cover (P.family.phi n)=E7MixedOriginalCanonicalActorR50.phiS (automorphism sigma r hr) (cover n))


variable
  (hAG : BrauerRealisationInput (LangCarrierGeometryR11.Ambient sigma r hr)) (hDG : BrauerRealisationInput (LangCarrierGeometryR11.normal sigma r hr))
  (hBG : BrauerRealisationInput (overgroup (LangCarrierGeometryR11.normal sigma r hr) (SemidirectProduct.inr (CyclicAutomorphismAmbient.generatorAut (automorphism sigma r hr))) (2^a)))
  (residue : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
  (hpublished : ∀ (ell : ℕ) (hell : ell.Prime), ell≠2 → ¬ ell∣3*P.family.p →
    letI : Fact ell.Prime := ⟨hell⟩
    (residue ell hell).SerreLatticeIndependenceInput ∧
      (residue ell hell).NavarroStableTraceInput (LangCarrierGeometryR11.normal sigma r hr))


variable
  (Ccover : UniversalPerfectCentralCover N (commutator (fixed sigma r)))
  (hCcover : Ccover.projection=cover)
  (hScenter : Subgroup.center (commutator (fixed sigma r))=⊥)
  (hnonabelian : ¬ IsMulCommutative (commutator (fixed sigma r)))
  (deltaS : MulAut (commutator (fixed sigma r))) (diagonalD : fixed sigma r)
  (hDiagonal : ∀ s : commutator (fixed sigma r),
    diagonalD*(s : fixed sigma r)*diagonalD⁻¹=(deltaS s : fixed sigma r))
  (hform : B3PairedStabilizerR44.InnerFieldDiagonalNormalForm
    (E7MixedOriginalCanonicalActorR50.phiS (automorphism sigma r hr)) deltaS)
  (hfaithful : Function.Injective
    (E7FixedOriginalCoordinatesR50.naturalAction (automorphism sigma r hr)))

open E7RationalSeriesBasicSetR44 OrdinaryCharacterAction
variable {BasisLabel : Type}
  (basisSeries : BasisLabel → Set (Irr (LangCarrierGeometryR11.normal sigma r hr)))
  (hpartition : ∀ i j chi, chi∈basisSeries i → chi∈basisSeries j → i=j)
  (basisPerm : (LangCarrierGeometryR11.Ambient sigma r hr) → BasisLabel → BasisLabel)
  (hperm : ∀ g t chi, chi∈basisSeries t →
    Irr.automorphism (MulAut.conjNormal g) chi∈basisSeries (basisPerm g t))
  (basisParameter : BasisLabel)
  (hseries : basisSeries basisParameter={chi | ∃ i : FactorFixedLabel,
    ∀ h : P.family.jdH,
      chi (E7FixedOriginalCoordinatesR50.adjointEquiv (automorphism sigma r hr) (pi h))=
        P.family.jdJ.character (P.family.jdIota P.family.jdT * P.family.jdY) i h})
  (FBasis : IntermediateField ℚ ℂ) [NumberField FBasis]
  (hCE : ∀ (ell : ℕ) (hell : ell.Prime), ell≠2 → ¬ell∣3*P.family.p →
    letI : Fact ell.Prime := ⟨hell⟩
    CEBasis (LangCarrierGeometryR11.normal sigma r hr) (residue ell hell) FBasis (basisSeries basisParameter))

variable (swapped : SignedSource N zN FactorSwappedLabel id)
  (hforms :
    (P.family.jdT = 1 ∧ ∃ v m : ℕ, Odd m ∧
      Nat.card swapped.Fscalarˣ = 2 ^ (v + 1) * m ∧
      orderOf swapped.family.jdT = 2 ^ (v + 2)) ∨
    (swapped.family.jdT = 1 ∧ ∃ v m : ℕ, Odd m ∧
      Nat.card P.Fscalarˣ = 2 ^ (v + 1) * m ∧
      orderOf P.family.jdT = 2 ^ (v + 2)))

include hzN htOne hscalar hy6 hOpposition hxi hExponent hconjugation hpi hpiCenter
  hcover hcoverCenter hsquare hindex hBrauer hFieldProjection hFieldD hFieldS
  hF hE hiota hprime hstable hcentral htheta hgate hLang horder hrange hm
  hAG hDG hBG hpublished hpartition hperm hseries hCE hforms hCcover hScenter hnonabelian hDiagonal hform hfaithful in
theorem original_fixed_all45_from_published_basis
    (hresidue : P.family.p%12=1 ∨ P.family.p%12=11) :
    Nat.card (P.series ∪ swapped.series : Set (Irr N))=45 ∧
      ∀ rho∈P.series ∪ swapped.series,
        Nonempty (CyclotomicMatchedPairRealization N rho.realization
          rho.realization.automorphismStabilizer) := by
  have hsets : ∀ chi : Irr (LangCarrierGeometryR11.normal sigma r hr),
    (∃ i : SingleIndex, ∀ h : P.family.jdH,
      chi (E7FixedOriginalCoordinatesR50.adjointEquiv (automorphism sigma r hr) (pi h))=P.family.jdJ.character
        (P.family.jdIota P.family.jdT * P.family.jdY) (singleLabel i) h) →
    ∀ (ell : ℕ) (hell : ell.Prime), ell≠2 → ¬ ell∣3*P.family.p →
      letI : Fact ell.Prime := ⟨hell⟩
      Nonempty (BlockBasisAt (LangCarrierGeometryR11.normal sigma r hr) (complement (SemidirectProduct.inr (CyclicAutomorphismAmbient.generatorAut (automorphism sigma r hr))) m) chi ell (residue ell hell)) := by
    intro chi hsource ell hell h2 h3
    letI : Fact ell.Prime := ⟨hell⟩
    have hchi : chi∈basisSeries basisParameter := by
      rw [hseries]
      obtain ⟨i,hi⟩ := hsource
      exact ⟨singleLabel i,hi⟩
    have hinv := E7OrderSixFixedSourceInvarianceR50.original_source_ambient_invariant
      zN P htOne hy6 oppositionWeyl hOpposition fieldWeyl hFieldProjection
      pi hpi (automorphism sigma r hr) hFieldD hresidue chi hsource
    exact ⟨blockBasisAt (LangCarrierGeometryR11.normal sigma r hr) basisSeries hpartition basisPerm hperm
      basisParameter chi hchi (residue ell hell) FBasis
      (complement (SemidirectProduct.inr (CyclicAutomorphismAmbient.generatorAut (automorphism sigma r hr))) m)
      hinv (hpublished ell hell h2 h3).1 (hCE ell hell h2 h3)⟩
  obtain ⟨_,hSingle⟩ := E7OrderSixOriginalFixedCanonicalR50.original_fixed_nine_full
    (zN:=zN) (hzN:=hzN) (P:=P) (htOne:=htOne) (hscalar:=hscalar)
    (hy6:=hy6) (oppositionWeyl:=oppositionWeyl) (hOpposition:=hOpposition) (xi:=xi) (hxi:=hxi)
    (hExponent:=hExponent) (hconjugation:=hconjugation) (hF:=hF) (hE:=hE) (sigma:=sigma)
    (r:=r) (hr:=hr) (C0:=C0) (iota0:=iota0) (hiota:=hiota)
    (hprime:=hprime) (hstable:=hstable) (T0:=T0) (hT:=hT) (hcentral:=hcentral)
    (thetaT:=thetaT) (htheta:=htheta) (hgate:=hgate) (hLang:=hLang) (horder:=horder)
    (a:=a) (m:=m) (hrange:=hrange) (hm:=hm) (pi:=pi)
    (hpi:=hpi) (hpiCenter:=hpiCenter) (cover:=cover) (hcover:=hcover) (hcoverCenter:=hcoverCenter)
    (hsquare:=hsquare) (hindex:=hindex) (hBrauer:=hBrauer) (fieldWeyl:=fieldWeyl) (hFieldProjection:=hFieldProjection)
    (hFieldD:=hFieldD) (hFieldS:=hFieldS) (hAG:=hAG) (hDG:=hDG) (hBG:=hBG)
    (residue:=residue) (hpublished:=hpublished) (hsets:=hsets) (Ccover:=Ccover) (hCcover:=hCcover)
    (hScenter:=hScenter) (hnonabelian:=hnonabelian) (deltaS:=deltaS) (diagonalD:=diagonalD) (hDiagonal:=hDiagonal)
    (hform:=hform) (hfaithful:=hfaithful)
    hresidue
  apply E7OrderSixOriginalAll45R50.original_all45_of_single zN P swapped hforms
  intro rho hrho
  obtain ⟨Q,hfield⟩ := hSingle rho hrho
  exact ⟨Q⟩

set_option pp.maxSteps 20000 in
#check original_fixed_all45_from_published_basis
end Feit.E7OrderSixOriginalFixedBasisAll45R50
