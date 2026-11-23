import Feit.E7OrderSixOriginalRationalFieldR48
import Feit.E7RationalParentConductorR43
import Feit.B3FaithfulSemidirectR44

/-! The SAME original rational-lift nine have ordinary upper extensions on
S semidirect its field automorphism, including the exchanged-parent branch.
Actual original quotient characters are constructed internally. Retained odd
uniqueness and the integral conductor theorem produce one X with rational
odd-middle restriction and field/conductor24*2^a*p. The uniform basic-set
source refers to that exact original cover trace; its descent from N to S is
an explicit applicability obligation. No chosen extension or field bound is
an input, and no mixed-factor matched conclusion is asserted here. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixOriginalRationalUpperR49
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
 theorem original_rational_nine_upper_extensions :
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
          (∀ n : N, X (SemidirectProduct.inl (cover n))=rho n) := by
  classical
  letI : Fintype S := Fintype.ofFinite S
  obtain ⟨hcount,hdata⟩ := E7OrderSixOriginalRationalFieldR48.original_rational_nine_fields
    zN hzN P htOne hscalar hy6 oppositionWeyl hOpposition xi hxi hExponent hconjugation
    pi hpi hpiCenter S cover hcover hcoverCenter hsquare hindex hBrauer
    fieldWeyl hFieldProjection phiD phiS hFieldD hFieldS
  refine ⟨hcount,?_⟩
  intro rho hrho
  obtain ⟨i,rhoS,chiD,hS,hQ,hSinv,hD,hDS,hreal,hfield,hdegree,_hfix⟩ := hdata rho hrho
  have hQnormal : (normalCharacter phiS (Irr.ofOrdinary rhoS)).field=⊥ := by
    rw [normalCharacter_field,Irr.field_ofOrdinary,hQ]
  have hinv := normalCharacter_invariant phiS (Irr.ofOrdinary rhoS) hSinv
  have ho : orderOf (generatorElement phiS)=2^a*m :=
    (B3FaithfulSemidirectR44.generator_order phiS).trans horder
  obtain ⟨X,hXodd,hXfield,hXconductor⟩ :=
    E7RationalParentConductorR43.exists_same_extension (normal phiS) (generatorElement phiS)
      (B3FaithfulSemidirectR44.complement phiS) a m ho hm hA hN hB
      (normalCharacter phiS (Irr.ofOrdinary rhoS)) hQnormal hinv
      (3*P.family.p) (by have hp := P.family.hp.pos; omega)
      residue hpublished (hsets rho hrho rhoS hS)
  have he : 8*2^a*(3*P.family.p)=24*2^a*P.family.p := by ring
  rw [he] at hXfield hXconductor
  refine ⟨i,rhoS,chiD,hS,hQ,hSinv,hD,hDS,hreal,hfield,hdegree,X,hXodd,hXfield,hXconductor,?_⟩
  intro n
  have hx := X.property (normalEquiv phiS (cover n))
  simpa only [normalEquiv_val,normalCharacter_apply,MulEquiv.symm_apply_apply,Irr.coe_ofOrdinary,hS] using hx

#check original_rational_nine_upper_extensions
end Feit.E7OrderSixOriginalRationalUpperR49
