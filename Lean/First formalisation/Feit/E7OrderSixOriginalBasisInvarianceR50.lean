import Feit.E7OrderSixOriginalRationalFieldR48
import Feit.CyclicAutomorphismCharacters

/-! Arbitrary original quotient realizations with the same literal cover
trace inherit the already constructed single-nine field invariance. This
closes the hsets supplier's universal character binder without choosing a
second parent, or assuming an invariant character as published input. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixOriginalBasisInvarianceR50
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

open CyclicAutomorphismAmbient

include hzN htOne hscalar hy6 hOpposition hxi hExponent hconjugation
  hpi hpiCenter hcover hcoverCenter hsquare hindex hBrauer hFieldProjection hFieldD hFieldS in
theorem original_single_descended_invariant
    (rho : Irr N) (hrho : rho∈P.single) (rhoS : OrdinaryIrreducibleCharacter S)
    (htrace : ∀ n : N, rhoS.character (cover n)=rho n) :
    ∀ s : S, rhoS.character (phiS s)=rhoS.character s := by
  obtain ⟨_,hdata⟩ := E7OrderSixOriginalRationalFieldR48.original_rational_nine_fields
    zN hzN P htOne hscalar hy6 oppositionWeyl hOpposition xi hxi hExponent hconjugation
    pi hpi hpiCenter S cover hcover hcoverCenter hsquare hindex hBrauer
    fieldWeyl hFieldProjection phiD phiS hFieldD hFieldS
  obtain ⟨i,rho0,chiD,hzero,hQ,hinv,hrest⟩ := hdata rho hrho
  have he (s : S) : rhoS.character s=rho0.character s := by
    obtain ⟨n,rfl⟩ := hcover s
    rw [htrace,hzero]
  intro s
  rw [he,he,hinv]

include hzN htOne hscalar hy6 hOpposition hxi hExponent hconjugation
  hpi hpiCenter hcover hcoverCenter hsquare hindex hBrauer hFieldProjection hFieldD hFieldS in
theorem original_single_normal_invariant
    (rho : Irr N) (hrho : rho∈P.single) (rhoS : OrdinaryIrreducibleCharacter S)
    (htrace : ∀ n : N, rhoS.character (cover n)=rho n)
    (g : Ambient phiS) (n : normal phiS) :
    normalCharacter phiS (Irr.ofOrdinary rhoS) (MulAut.conjNormal g n)=
      normalCharacter phiS (Irr.ofOrdinary rhoS) n := by
  exact normalCharacter_invariant phiS (Irr.ofOrdinary rhoS)
    (original_single_descended_invariant
      zN hzN P htOne hscalar hy6 oppositionWeyl hOpposition xi hxi hExponent hconjugation
    pi hpi hpiCenter S cover hcover hcoverCenter hsquare hindex hBrauer
    fieldWeyl hFieldProjection phiD phiS hFieldD hFieldS rho hrho rhoS htrace) g n

set_option pp.maxSteps 20000 in
#check original_single_descended_invariant
set_option pp.maxSteps 20000 in
#check original_single_normal_invariant
end Feit.E7OrderSixOriginalBasisInvarianceR50
