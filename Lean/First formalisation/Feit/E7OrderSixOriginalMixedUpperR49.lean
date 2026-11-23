import Feit.E7OrderSixOriginalRationalUpperR49
import Feit.E7OrderSixOriginalExchangedParentR49
import Feit.E7OrderSixParentTwistR49

/-! Original exchanged-parent Step4: the SAME original singleton supplies
rhoS, chiD, its rational normal/field upper X and its nontrivial invariant
quotient sign lambda. The field square on the adjoint normal subgroup is
derived from the literal original cover/embedding squares. Neither parent
exchange nor a twist/covariance outcome is a source input. The subsequent
mixed-factor lower geometry and common returns remain separate. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixOriginalMixedUpperR49
open E7OrderSixOriginalAllPairedR48 E7OrderSixOriginalLabelsR48
open E7OrderSixOriginalCensusR48 E7A7OriginalFamilyR44
open E7OrderSixMovedScalarR48 E7D4OriginalSelectedJordanR45
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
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

variable (a m : ℕ) (horder : orderOf phiS=2^a*m) (hm : Odd m)
  (hA : BrauerRealisationInput (Ambient phiS))
  (hN : BrauerRealisationInput (normal phiS))
  (hB : BrauerRealisationInput (overgroup (normal phiS) (generatorElement phiS) (2^a)))
  (residue : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
  (hpublished : ∀ (ell : ℕ) (hell : ell.Prime), ell≠2 → ¬ ell∣3*P.family.p →
    letI : Fact ell.Prime := ⟨hell⟩
    (residue ell hell).SerreLatticeIndependenceInput ∧
      (residue ell hell).NavarroStableTraceInput (normal phiS))
  (hsets : ∀ rho ∈ P.single, ∀ rhoS : OrdinaryIrreducibleCharacter S,
    (∀ n : N, rhoS.character (cover n)=rho n) →
    ∀ (ell : ℕ) (hell : ell.Prime), ell≠2 → ¬ ell∣3*P.family.p →
      letI : Fact ell.Prime := ⟨hell⟩
      Nonempty (BlockBasisAt (normal phiS) (complement (generatorElement phiS) m)
        (normalCharacter phiS (Irr.ofOrdinary rhoS)) ell (residue ell hell)))

include hzN htOne hscalar hy6 hOpposition hxi hExponent hconjugation
  hpi hpiCenter hcover hcoverCenter hsquare hindex hBrauer hFieldProjection hFieldD hFieldS
  horder hm hA hN hB hpublished hsets in
 theorem original_mixed_nine_upper_and_twist
    (hresidue : P.family.p%12=5 ∨ P.family.p%12=7) :
    Nat.card P.single=9 ∧
    ∀ rho ∈ P.single, ∃ i : SingleIndex,
      ∃ rhoS : OrdinaryIrreducibleCharacter S,
      ∃ chiD : OrdinaryIrreducibleCharacter Abar,
        (∀ n : N, rhoS.character (cover n)=rho n) ∧ rhoS.field=⊥ ∧
        (∀ s : S, rhoS.character (phiS s)=rhoS.character s) ∧
        (∀ h : P.family.jdH, chiD.character (pi h)=P.family.jdJ.character
          (P.family.jdIota P.family.jdT * P.family.jdY) (singleLabel i) h) ∧
        (∀ s : S, chiD.character (s : Abar)=rhoS.character s) ∧
        (∀ d : Abar, star (chiD.character d)=chiD.character d) ∧
        chiD.field≤cyclotomicField 12 ∧ Module.finrank ℚ chiD.field≤2 ∧
        ∃ X : CharacterExtensions (normal phiS) (normalCharacter phiS (Irr.ofOrdinary rhoS)),
          (∀ b : overgroup (normal phiS) (generatorElement phiS) (2^a),
            X (b : Ambient phiS)∈(⊥ : IntermediateField ℚ ℂ)) ∧
          X.val.field≤cyclotomicField (24*2^a*P.family.p) ∧
          X.val.conductor∣24*2^a*P.family.p ∧
          (∀ n : N, X (SemidirectProduct.inl (cover n))=rho n) ∧
          (¬ ∀ d : Abar, chiD.character (phiD d)=chiD.character d) ∧
          ∃ lambda : Abar →* ℂˣ,
            lambda≠1 ∧ (∀ s : S, lambda (s : Abar)=1) ∧
            (∀ d : Abar, lambda d^2=1) ∧
            (∀ d : Abar, lambda (phiD d)=lambda d) ∧
            (∀ d : Abar, chiD.character (phiD d)=(lambda d : ℂ)*chiD.character d) ∧
            (∀ d : Abar, chiD.character d=(lambda d : ℂ)*chiD.character (phiD d)) := by
  obtain ⟨hcount,hdata⟩ := E7OrderSixOriginalRationalUpperR49.original_rational_nine_upper_extensions
    zN hzN P htOne hscalar hy6 oppositionWeyl hOpposition xi hxi hExponent hconjugation
    pi hpi hpiCenter S cover hcover hcoverCenter hsquare hindex hBrauer
    fieldWeyl hFieldProjection phiD phiS hFieldD hFieldS
    a m horder hm hA hN hB residue hpublished hsets
  have hphi (s : S) : phiD (s : Abar)=(phiS s : Abar) := by
    obtain ⟨n,rfl⟩ := hcover s
    calc
      phiD (cover n : Abar)=phiD (pi (P.family.jdEmbedding n)) := congrArg phiD (hsquare n)
      _=pi (P.family.jdFieldH (P.family.jdEmbedding n)) := (hFieldD _).symm
      _=pi (P.family.jdEmbedding (P.family.phi n)) := congrArg pi (P.family.jdHfieldEmbedding n)
      _=(cover (P.family.phi n) : Abar) := (hsquare _).symm
      _=(phiS (cover n) : Abar) := congrArg Subtype.val (hFieldS n)
  refine ⟨hcount,?_⟩
  intro rho hrho
  obtain ⟨i,rhoS,chiD,hS,hQ,hSinv,hD,hDS,hreal,hfield,hdegree,X,hodd,hXfield,hcond,htrace⟩ :=
    hdata rho hrho
  have hnot := E7OrderSixOriginalExchangedParentR49.original_descended_parent_not_fixed
    P.family htOne hy6 oppositionWeyl hOpposition fieldWeyl hFieldProjection
    pi phiD hFieldD hresidue i chiD hD
  obtain ⟨lambda,hlambda⟩ := E7OrderSixParentTwistR49.original_parent_twist
    S hindex phiD phiS hphi rhoS chiD hDS hSinv hnot
  exact ⟨i,rhoS,chiD,hS,hQ,hSinv,hD,hDS,hreal,hfield,hdegree,X,
    hodd,hXfield,hcond,htrace,hnot,lambda,hlambda⟩

set_option pp.maxSteps 20000 in
#check original_mixed_nine_upper_and_twist
end Feit.E7OrderSixOriginalMixedUpperR49
