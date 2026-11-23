import Feit.E7OrderSixOriginalRationalQuotientR48
import Feit.E7OrderSixRationalFieldActionR48

/-! Same rational nine with their original field automorphism. The literal
normal trace is fixed for every allowed prime residue. Each constructed
adjoint parent is field-fixed in the1/11 cases; no parent extension is
asserted in the5/7 exchanged cases. All traces refer to the same quotient
characters produced from the actual original singleton family. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixOriginalRationalFieldR48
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
theorem original_rational_nine_fields :
    Nat.card P.single=9 ∧
    ∀ rho ∈ P.single, ∃ i : SingleIndex,
      ∃ rhoS : OrdinaryIrreducibleCharacter S,
      ∃ chiD : OrdinaryIrreducibleCharacter Abar,
        (∀ n : N, rhoS.character (cover n)=rho n) ∧ rhoS.field=⊥ ∧
        (∀ s : S, rhoS.character (phiS s)=rhoS.character s) ∧
        (∀ h : P.family.jdH, chiD.character (pi h)=
          P.family.jdJ.character (P.family.jdIota P.family.jdT * P.family.jdY) (singleLabel i) h) ∧
        (∀ n : S, chiD.character (n : Abar)=rhoS.character n) ∧
        (∀ a : Abar, star (chiD.character a)=chiD.character a) ∧
        chiD.field≤cyclotomicField 12 ∧ Module.finrank ℚ chiD.field≤2 ∧
        ((P.family.p%12=1 ∨ P.family.p%12=11) →
          ∀ d : Abar, chiD.character (phiD d)=chiD.character d) := by
  obtain ⟨hcount,hdata⟩ := E7OrderSixOriginalRationalQuotientR48.original_rational_nine_quotients
    zN hzN P htOne hscalar hy6 oppositionWeyl hOpposition xi hxi hExponent hconjugation
    pi hpi hpiCenter S cover hcover hcoverCenter hsquare hindex hBrauer
  refine ⟨hcount,?_⟩
  intro rho hrho
  obtain ⟨i,rhoS,chiD,hS,hQ,hD,hDS,hreal,hfield,hdegree⟩ := hdata rho hrho
  have hp12 : (P.family.jdIota P.family.jdT * P.family.jdY)^12=1 := by
    simpa only [htOne,map_one,one_mul] using P.family.jdHy12
  have hp6 : (P.family.jdIota P.family.jdT * P.family.jdY)^6=P.family.jdIota (-1) := by
    simpa only [htOne,map_one,one_mul] using hy6
  have hop : P.family.jdU0 * (P.family.jdIota P.family.jdT * P.family.jdY) * P.family.jdU0⁻¹=
      (P.family.jdIota P.family.jdT * P.family.jdY)^11 := by
    simpa only [htOne,map_one,one_mul] using P.family.jdHu
  have htrace (n : N) :
      P.family.jdJ.character (P.family.jdIota P.family.jdT * P.family.jdY) (singleLabel i)
        (P.family.jdEmbedding n : P.family.jdH)=rho n := by
    rw [← hD,← hsquare,hDS,hS]
  have hnormal (n : N) : rho (P.family.phi n)=rho n := by
    rw [← htrace (P.family.phi n),← P.family.jdHfieldEmbedding,← htrace n]
    exact E7OrderSixRationalFieldActionR48.original_normal_field_invariant
      P.family.jdIota P.family.jdSigma P.family.jdF (-1) P.family.jdHminus
      (P.family.jdIota P.family.jdT * P.family.jdY) P.family.jdU0 hp12 hp6 hop P.family.jdHuF
      P.family.jdM P.family.jdJ (oppositionWeyl i) (singleLabel i) (hOpposition i)
      P.family.jdFieldH P.family.jdFieldLabel (fieldWeyl i) P.family.p P.family.hodd P.family.hp12
      (P.family.jdHfieldCharacter (singleLabel i)) (hFieldProjection i) (P.family.jdEmbedding n)
  refine ⟨i,rhoS,chiD,hS,hQ,?_,hD,hDS,hreal,hfield,hdegree,?_⟩
  · intro s
    obtain ⟨n,rfl⟩ := hcover s
    rw [← hFieldS,hS,hS,hnormal]
  · intro hresidue d
    obtain ⟨h,rfl⟩ := hpi d
    rw [← hFieldD,hD,hD]
    exact E7OrderSixRationalFieldActionR48.original_parent_field_fixed
      P.family.jdIota P.family.jdSigma P.family.jdF (-1)
      (P.family.jdIota P.family.jdT * P.family.jdY) P.family.jdU0 hp12 hp6 hop P.family.jdHuF
      P.family.jdM P.family.jdJ (oppositionWeyl i) (singleLabel i) (hOpposition i)
      P.family.jdFieldH P.family.jdFieldLabel (fieldWeyl i) P.family.p P.family.hodd P.family.hp12
      (P.family.jdHfieldCharacter (singleLabel i)) (hFieldProjection i) hresidue h

end Feit.E7OrderSixOriginalRationalFieldR48
