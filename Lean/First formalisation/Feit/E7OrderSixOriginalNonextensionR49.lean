import Feit.E7OrderSixOriginalRationalFieldR48
import Feit.E7OrderSixOriginalExchangedParentR49
import Feit.E7OrderSixNonextensionR49

/-! The original exchanged nine do not extend to the original ambient I.
The SAME actual Jordan parent is constructed internally and proved exchanged;
the index-two torsor argument rules out every possible parent extension.
The ambient map and literal field conjugation are structural group inputs,
not a character nonextension premise. No conductor/basic-set input is needed. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixOriginalNonextensionR49
open E7OrderSixOriginalAllPairedR48 E7OrderSixOriginalLabelsR48
open E7OrderSixOriginalCensusR48 E7A7OriginalFamilyR44
open E7OrderSixMovedScalarR48 E7D4OriginalSelectedJordanR45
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

include hzN htOne hscalar hy6 hOpposition hxi hExponent hconjugation
  hpi hpiCenter hcover hcoverCenter hsquare hindex hBrauer hFieldProjection hFieldD hFieldS in
theorem original_mixed_nine_do_not_extend
    (hresidue : P.family.p%12=5 ∨ P.family.p%12=7)
    {I : Type} [Group I] (j : Abar →* I) (h : I)
    (hconj : ∀ d : Abar, j (phiD d)=h*j d*h⁻¹) :
    ∀ rho ∈ P.single,
      ¬ ∃ R : OrdinaryIrreducibleCharacter I,
        ∀ n : N, R.character (j (cover n : Abar))=rho n := by
  obtain ⟨_hcount,hdata⟩ := E7OrderSixOriginalRationalFieldR48.original_rational_nine_fields
    zN hzN P htOne hscalar hy6 oppositionWeyl hOpposition xi hxi hExponent hconjugation
    pi hpi hpiCenter S cover hcover hcoverCenter hsquare hindex hBrauer
    fieldWeyl hFieldProjection phiD phiS hFieldD hFieldS
  have hphi (s : S) : phiD (s : Abar)=(phiS s : Abar) := by
    obtain ⟨n,rfl⟩ := hcover s
    calc
      phiD (cover n : Abar)=phiD (pi (P.family.jdEmbedding n)) := congrArg phiD (hsquare n)
      _=pi (P.family.jdFieldH (P.family.jdEmbedding n)) := (hFieldD _).symm
      _=pi (P.family.jdEmbedding (P.family.phi n)) := congrArg pi (P.family.jdHfieldEmbedding n)
      _=(cover (P.family.phi n) : Abar) := (hsquare _).symm
      _=(phiS (cover n) : Abar) := congrArg Subtype.val (hFieldS n)
  intro rho hrho
  obtain ⟨i,rhoS,chiD,hS,_hQ,_hSinv,hD,hDS,_hreal,_hfield,_hdegree,_hfix⟩ := hdata rho hrho
  have hnot := E7OrderSixOriginalExchangedParentR49.original_descended_parent_not_fixed
    P.family htOne hy6 oppositionWeyl hOpposition fieldWeyl hFieldProjection
    pi phiD hFieldD hresidue i chiD hD
  have hno := E7OrderSixNonextensionR49.no_ambient_extension
    S hindex phiD phiS hphi j h hconj rhoS chiD hDS hnot
  rintro ⟨R,hR⟩
  apply hno
  refine ⟨R,?_⟩
  intro s
  obtain ⟨n,rfl⟩ := hcover s
  exact (hR n).trans (hS n).symm

set_option pp.maxSteps 20000 in
#check original_mixed_nine_do_not_extend
end Feit.E7OrderSixOriginalNonextensionR49
