import Feit.E7OrderSixOriginalRationalFieldR48
import Feit.CyclicAutomorphismCharacters

/-! Every original singleton parent in the fixed-prime branch is invariant.
The actual source-character equality and projective field square transport
the retained Jordan field calculation; the original cyclic ambient then
supplies invariance under every inner/field element. No invariant-character
set, basic-set spanning, or character extension outcome is a premise. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7OrderSixFixedSourceInvarianceR50
open E7OrderSixOriginalAllPairedR48 E7OrderSixOriginalLabelsR48
open E7OrderSixOriginalCensusR48 E7A7OriginalFamilyR44
open E7OrderSixMovedScalarR48 E7D4OriginalSelectedJordanR45
open CyclicAutomorphismAmbient

variable {N : Type} [Group N] [Fintype N]
  (zN : Subgroup.center N)
  (P : SignedSource N zN FactorFixedLabel component)
  (htOne : P.family.jdT=1)
  (hy6 : P.family.jdY^6=P.family.jdIota (-1))
  (oppositionWeyl : SingleIndex → ℕ → P.family.jdW)
  (hOpposition : ∀ i : SingleIndex, ∀ m, (2*m+1).Coprime 12 → ∀ v,
    P.family.jdJ.projection
      (P.family.jdJ.conjugationLabel ((P.family.jdIota P.family.jdT * P.family.jdY)^(2*m+1))
        (selectedOpposition P.family.jdU0 (2*m+1)) (singleLabel i)) v=
      P.family.jdJ.projection (singleLabel i)
        (oppositionWeyl i m*v*(oppositionWeyl i m)⁻¹))
  (fieldWeyl : SingleIndex → P.family.jdW)
  (hFieldProjection : ∀ i : SingleIndex, ∀ v,
    P.family.jdJ.projection (P.family.jdFieldLabel (singleLabel i)) v=
      P.family.jdJ.projection (singleLabel i) (fieldWeyl i*v*(fieldWeyl i)⁻¹))
  {D : Type} [Group D]
  (pi : P.family.jdH →* D) (hpi : Function.Surjective pi)
  (phiD : MulAut D)
  (hFieldD : ∀ h, pi (P.family.jdFieldH h)=phiD (pi h))
  (hresidue : P.family.p%12=1 ∨ P.family.p%12=11)
  (chi : Irr (normal phiD))
  (hsource : ∃ i : SingleIndex, ∀ h : P.family.jdH,
    chi (normalEquiv phiD (pi h))=
      P.family.jdJ.character (P.family.jdIota P.family.jdT * P.family.jdY) (singleLabel i) h)

include htOne hy6 hOpposition hFieldProjection hpi hFieldD hresidue hsource in
theorem original_source_field_fixed (d : D) :
    chi (normalEquiv phiD (phiD d))=chi (normalEquiv phiD d) := by
  obtain ⟨i,hi⟩ := hsource
  have hp12 : (P.family.jdIota P.family.jdT * P.family.jdY)^12=1 := by
    simpa only [htOne,map_one,one_mul] using P.family.jdHy12
  have hp6 : (P.family.jdIota P.family.jdT * P.family.jdY)^6=P.family.jdIota (-1) := by
    simpa only [htOne,map_one,one_mul] using hy6
  have hop : P.family.jdU0 * (P.family.jdIota P.family.jdT * P.family.jdY) * P.family.jdU0⁻¹=
      (P.family.jdIota P.family.jdT * P.family.jdY)^11 := by
    simpa only [htOne,map_one,one_mul] using P.family.jdHu
  obtain ⟨h,rfl⟩ := hpi d
  rw [←hFieldD,hi,hi]
  exact E7OrderSixRationalFieldActionR48.original_parent_field_fixed
    P.family.jdIota P.family.jdSigma P.family.jdF (-1)
    (P.family.jdIota P.family.jdT * P.family.jdY) P.family.jdU0 hp12 hp6 hop P.family.jdHuF
    P.family.jdM P.family.jdJ (oppositionWeyl i) (singleLabel i) (hOpposition i)
    P.family.jdFieldH P.family.jdFieldLabel (fieldWeyl i) P.family.p P.family.hodd P.family.hp12
    (P.family.jdHfieldCharacter (singleLabel i)) (hFieldProjection i) hresidue h

include htOne hy6 hOpposition hFieldProjection hpi hFieldD hresidue hsource in
theorem original_source_ambient_invariant (a : Ambient phiD) (x : normal phiD) :
    chi (conjugationAction (normal phiD) a x)=chi x := by
  let chiD : Irr D := Irr.ofOrdinary (chi.realization.pullback
    (normalEquiv phiD).toMonoidHom (normalEquiv phiD).surjective)
  have hd (d : D) : chiD d=chi (normalEquiv phiD d) := by
    change chi.realization.character (normalEquiv phiD d)=_
    exact congrFun chi.realization_character (normalEquiv phiD d)
  have hfix (d : D) : chiD (phiD d)=chiD d := by
    rw [hd,hd]
    exact original_source_field_fixed zN P htOne hy6 oppositionWeyl hOpposition
      fieldWeyl hFieldProjection pi hpi phiD hFieldD hresidue chi hsource d
  have hn (y : normal phiD) : normalCharacter phiD chiD y=chi y := by
    rw [normalCharacter_apply,hd,MulEquiv.apply_symm_apply]
  have h := normalCharacter_invariant phiD chiD hfix a x
  rw [hn,hn] at h
  exact h

set_option pp.maxSteps 20000 in
#check original_source_field_fixed
#check original_source_ambient_invariant
end Feit.E7OrderSixFixedSourceInvarianceR50
