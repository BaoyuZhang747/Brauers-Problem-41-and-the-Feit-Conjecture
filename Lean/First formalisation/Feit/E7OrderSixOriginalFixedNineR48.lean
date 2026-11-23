import Feit.E7OrderSixOriginalRationalFieldR48
import Feit.E7OrderSixOriginalRealGeometryR48

/-! Same original rational-lift nine, fixed-parent residues1/11: choose their
actual quotient parent internally, derive its field/real/invariance inputs,
transport through the literal original adjoint/derived group copies, and
invoke the native prime-Levi/Lang construction. The final pair affords the
same original rho on its full cover stabilizer with lower field24*p. No
chosen parent, extension, lower carrier or matched outcome is supplied.
Exact group-copy squares and original27-series basic-set inputs remain. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixOriginalFixedNineR48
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
  {Abar : Type} [Group Abar] [Finite Abar]
  (pi : P.family.jdH →* Abar) (hpi : Function.Surjective pi)
  (hpiCenter : pi.ker≤Subgroup.center P.family.jdH)
  (S : Subgroup Abar) [S.Normal] [IsCyclic (Abar ⧸ S)]
  (cover : N →* S) (hcover : Function.Surjective cover)
  (hcoverCenter : cover.ker≤Subgroup.center N)
  (hsquare : ∀ n : N, (cover n : Abar)=pi (P.family.jdEmbedding n : P.family.jdH))
  (hindex : Nat.card (Abar ⧸ S)=2) (hBrauer : BrauerRealisationInput Abar)

variable (fieldWeyl : SingleIndex → P.family.jdW)
  (hFieldProjection : ∀ i : SingleIndex, ∀ v,
    P.family.jdJ.projection (P.family.jdFieldLabel (singleLabel i)) v=
      P.family.jdJ.projection (singleLabel i) (fieldWeyl i*v*(fieldWeyl i)⁻¹))
  (phiD : MulAut Abar) (phiS : MulAut S)
  (hFieldD : ∀ h, pi (P.family.jdFieldH h)=phiD (pi h))
  (hFieldS : ∀ n : N, cover (P.family.phi n)=phiS (cover n))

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
local notation "AG" => LangCarrierGeometryR11.Ambient sigma r hr
local notation "DG" => LangCarrierGeometryR11.normal sigma r hr
local notation "SG" => E7DiagonalE6DerivedR44.derived sigma r hr
local notation "phig" => SemidirectProduct.inr
  (CyclicAutomorphismAmbient.generatorAut (automorphism sigma r hr))

variable [hSGNormal : ((E7DiagonalE6DerivedR44.derived sigma r hr)).Normal]
  (eD : Abar ≃* (LangCarrierGeometryR11.normal sigma r hr)) (eS : S ≃* (E7DiagonalE6DerivedR44.derived sigma r hr))
  (hDSquare : ∀ s : S, (eD (s : Abar) : (LangCarrierGeometryR11.Ambient sigma r hr))=(eS s : (LangCarrierGeometryR11.Ambient sigma r hr)))
  (hFieldSquare : ∀ d : Abar, eD (phiD d)=MulAut.conjNormal (SemidirectProduct.inr (CyclicAutomorphismAmbient.generatorAut (automorphism sigma r hr))) (eD d))
  (modelCover : UniversalPerfectCentralCover N (E7DiagonalE6DerivedR44.derived sigma r hr))
  (hCoverSquare : ∀ n : N, eS (cover n)=modelCover.projection n)
  (hSGCenter : Subgroup.center (E7DiagonalE6DerivedR44.derived sigma r hr)=⊥)
  (hnonabelian : ¬ IsMulCommutative (E7DiagonalE6DerivedR44.derived sigma r hr))
  (hsplit : ((LangCarrierGeometryR11.normal sigma r hr)).IsComplement' (Subgroup.zpowers (SemidirectProduct.inr (CyclicAutomorphismAmbient.generatorAut (automorphism sigma r hr)))))
  (hAG : BrauerRealisationInput (LangCarrierGeometryR11.Ambient sigma r hr)) (hDG : BrauerRealisationInput (LangCarrierGeometryR11.normal sigma r hr))
  (hBG : BrauerRealisationInput (overgroup (LangCarrierGeometryR11.normal sigma r hr) (SemidirectProduct.inr (CyclicAutomorphismAmbient.generatorAut (automorphism sigma r hr))) (2^a)))
  (residue : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
  (hpublished : ∀ (ell : ℕ) (hell : ell.Prime), ell≠2 → ¬ ell∣3*P.family.p →
    letI : Fact ell.Prime := ⟨hell⟩
    (residue ell hell).SerreLatticeIndependenceInput ∧
      (residue ell hell).NavarroStableTraceInput (LangCarrierGeometryR11.normal sigma r hr))
  (hsets : ∀ chi : Irr (LangCarrierGeometryR11.normal sigma r hr),
    (∃ i : SingleIndex, ∀ h : P.family.jdH,
      chi (eD (pi h))=P.family.jdJ.character
        (P.family.jdIota P.family.jdT * P.family.jdY) (singleLabel i) h) →
    ∀ (ell : ℕ) (hell : ell.Prime), ell≠2 → ¬ ell∣3*P.family.p →
      letI : Fact ell.Prime := ⟨hell⟩
      Nonempty (BlockBasisAt (LangCarrierGeometryR11.normal sigma r hr) (complement (SemidirectProduct.inr (CyclicAutomorphismAmbient.generatorAut (automorphism sigma r hr))) m) chi ell (residue ell hell)))
  (hcentralizer : Subgroup.centralizer ((E7DiagonalE6DerivedR44.derived sigma r hr) : Set (LangCarrierGeometryR11.Ambient sigma r hr))=⊥)
  (hfull : Function.Surjective (conjugationAction (E7DiagonalE6DerivedR44.derived sigma r hr)))

include hzN htOne hscalar hy6 hOpposition hxi hExponent hconjugation hpi hpiCenter
  hcover hcoverCenter hsquare hindex hBrauer hFieldProjection hFieldD hFieldS
  hF hE hiota hprime hstable hcentral htheta hgate hLang horder hrange hm
  hDSquare hFieldSquare hCoverSquare hSGCenter hnonabelian hsplit hAG hDG hBG
  hpublished hsets hcentralizer hfull in
theorem original_fixed_nine_full_stabilizer
    (hresidue : P.family.p%12=1 ∨ P.family.p%12=11) :
    Nat.card P.single=9 ∧
    ∀ rho ∈ P.single,
      ∃ Q : CyclotomicMatchedPairRealization N rho.realization rho.realization.automorphismStabilizer,
        Q.pair.alpha.field=cyclotomicField (24*P.family.p) := by
  obtain ⟨hcount,hdata⟩ := E7OrderSixOriginalRationalFieldR48.original_rational_nine_fields
    zN hzN P htOne hscalar hy6 oppositionWeyl hOpposition xi hxi hExponent hconjugation
    pi hpi hpiCenter S cover hcover hcoverCenter hsquare hindex hBrauer
    fieldWeyl hFieldProjection phiD phiS hFieldD hFieldS
  refine ⟨hcount,?_⟩
  intro rho hrho
  obtain ⟨i,rhoS,chiD,hS,hQ,hSinv,hD,hDS,hreal,hfield,hdegree,hfix⟩ := hdata rho hrho
  let chiG : Irr DG := Irr.ofOrdinary (chiD.pullbackOfEquiv eD.symm)
  let rhoG : Irr SG := Irr.ofOrdinary (rhoS.pullbackOfEquiv eS.symm)
  have hrestrict (s : SG) (hs : s.val∈DG) : chiG ⟨s.val,hs⟩=rhoG s := by
    change chiD.character (eD.symm ⟨s.val,hs⟩)=rhoS.character (eS.symm s)
    have he : eD.symm ⟨s.val,hs⟩=(eS.symm s : Abar) := by
      apply eD.injective
      apply Subtype.ext
      rw [eD.apply_symm_apply,hDSquare,eS.apply_symm_apply]
    rw [he,hDS]
  have hrealG (d : DG) : star (chiG d)=chiG d := hreal (eD.symm d)
  have hfieldG : chiG.field≤cyclotomicField 12 := by
    simpa only [chiG,Irr.field_ofOrdinary,OrdinaryIrreducibleCharacter.pullbackOfEquiv,
      OrdinaryIrreducibleCharacter.pullback_field] using hfield
  have hdegreeG : Module.finrank ℚ chiG.field≤2 := by
    have hfieldEq : chiG.field=chiD.field :=
      (Irr.field_ofOrdinary (chiD.pullbackOfEquiv eD.symm)).trans
        (chiD.pullback_field eD.symm.toMonoidHom eD.symm.surjective)
    have hdim : Module.finrank ℚ chiG.field=Module.finrank ℚ chiD.field :=
      congrArg (fun K : IntermediateField ℚ ℂ => Module.finrank ℚ K) hfieldEq
    exact hdim.symm ▸ hdegree
  have hfixG (d : DG) : chiG (MulAut.conjNormal phig d)=chiG d := by
    obtain ⟨x,rfl⟩ := eD.surjective d
    change chiD.character (eD.symm (MulAut.conjNormal phig (eD x)))=chiD.character (eD.symm (eD x))
    rw [← hFieldSquare,eD.symm_apply_apply,eD.symm_apply_apply]
    exact hfix hresidue x
  have hsource : ∃ i : SingleIndex, ∀ h : P.family.jdH,
      chiG (eD (pi h))=P.family.jdJ.character
        (P.family.jdIota P.family.jdT * P.family.jdY) (singleLabel i) h := by
    refine ⟨i,?_⟩
    intro h
    change chiD.character (eD.symm (eD (pi h)))=_
    rw [eD.symm_apply_apply,hD]
  have hchar (n : N) : rho.realization.character n=rhoG (modelCover.projection n) := by
    change rho.realization.character n=rhoS.character (eS.symm (modelCover.projection n))
    rw [← hCoverSquare,eS.symm_apply_apply,hS,Irr.realization_character]
  have hp3 : P.family.p≠3 := by
    intro he
    have hc := P.family.hp12
    rw [he] at hc
    norm_num at hc
  exact E7OrderSixOriginalRealGeometryR48.exists_original_real_cover_pair
    P.family.p P.family.hp P.family.hodd hF hE sigma r hr C0 iota0 hiota hprime hstable
    T0 hT hcentral thetaT htheta hgate hLang horder a m hrange hm hp3 hnonabelian hsplit
    chiG rhoG hrestrict hrealG hdegreeG hfieldG hfixG hAG hDG hBG residue hpublished
    (hsets chiG hsource) hcentralizer hfull modelCover hSGCenter rho.realization hchar

end Feit.E7OrderSixOriginalFixedNineR48
