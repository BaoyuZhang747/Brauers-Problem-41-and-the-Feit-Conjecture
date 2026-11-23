import Feit.E7OrderSixOriginalFamilyInputsR48
import Feit.E7OrderSixRationalFieldActionR48

/-! The actual exchanged parents in original order-six Step4. For p=5 or7
mod12, the SAME field-power formula and opposition projection give the
nonidentity component label. Injectivity of the SAME Jordan map proves the
parent is not field fixed; the literal adjoint quotient transports this
obstruction. No exchanged-character or nonextension outcome is an input. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixOriginalExchangedParentR49
open E7OrderSixOriginalFamilyInputsR48 E7OrderSixOriginalLabelsR48
open E7OrderSixMovedScalarR48 E7OrderSixSelectedJordanR47
variable {N : Type} [Group N] [Fintype N]
  (P : FamilySource N FactorFixedLabel component) (htOne : P.jdT=1)
  (hy6 : P.jdY^6=P.jdIota (-1))
  (oppositionWeyl : SingleIndex → ℕ → P.jdW)
  (hOpposition : ∀ i : SingleIndex, ∀ m, (2*m+1).Coprime 12 → ∀ v,
    P.jdJ.projection
      (P.jdJ.conjugationLabel ((P.jdIota P.jdT*P.jdY)^(2*m+1))
        (selectedOpposition P.jdU0 (2*m+1)) (singleLabel i)) v=
      P.jdJ.projection (singleLabel i) (oppositionWeyl i m*v*(oppositionWeyl i m)⁻¹))
  (fieldWeyl : SingleIndex → P.jdW)
  (hFieldProjection : ∀ i : SingleIndex, ∀ v,
    P.jdJ.projection (P.jdFieldLabel (singleLabel i)) v=
      P.jdJ.projection (singleLabel i) (fieldWeyl i*v*(fieldWeyl i)⁻¹))

include htOne hy6 hOpposition hFieldProjection in
 theorem original_field_exchanges_parent (hresidue : P.p%12=5 ∨ P.p%12=7)
    (i : SingleIndex) (h : P.jdH) :
    P.jdJ.character (P.jdIota P.jdT*P.jdY) (singleLabel i) (P.jdFieldH h)=
      P.jdJ.character (P.jdIota P.jdT*P.jdY) (component (singleLabel i)) h := by
  let y := P.jdIota P.jdT*P.jdY
  obtain ⟨m,hm⟩ := P.hodd
  have hpm : P.p=2*m+1 := by omega
  have hn : (2*m+1).Coprime 12 := hpm ▸ P.hp12
  have hy12 : y^12=1 := by simpa only [y,htOne,map_one,one_mul] using P.jdHy12
  have hy6' : y^6=P.jdIota (-1) := by simpa only [y,htOne,map_one,one_mul] using hy6
  have hu : P.jdU0*y*P.jdU0⁻¹=y^11 := by
    simpa only [y,htOne,map_one,one_mul] using P.jdHu
  have hs : scalarSign (-1 : P.jdKˣ) (2*m+1) = -1 := by
    rcases hresidue with hh|hh <;> simp [scalarSign,← hpm,hh]
  have hlabel := selected_label_fixed P.jdIota P.jdSigma P.jdF y P.jdM P.jdJ m
    (selectedOpposition P.jdU0 (2*m+1)) (oppositionWeyl i m) (singleLabel i) (hOpposition i m hn)
  have hfield : P.jdFieldLabel (singleLabel i)=singleLabel i := by
    apply P.jdJ.projection_injective
    funext v
    exact (hFieldProjection i v).trans (P.jdJ.projection_class (singleLabel i) v (fieldWeyl i))
  have hchar := P.jdJ.conjugation_character (y^(2*m+1))
    (selectedOpposition P.jdU0 (2*m+1))
    (selected_opposition_fixed P.jdF P.jdU0 P.jdHuF _) (singleLabel i)
  rw [original_moved_power P.jdIota (-1) y P.jdU0 hy12 hy6' hu _ hn,hs,hlabel] at hchar
  have hcomponent := P.componentSource.hconjugation P.jdHnw (component (singleLabel i))
  change P.jdJ.character (P.jdNw*y*P.jdNw⁻¹) (component (component (singleLabel i)))=
    P.jdJ.character y (component (singleLabel i)) at hcomponent
  rw [component_involutive,P.jdHswap] at hcomponent
  calc
    _=P.jdJ.character (y^(2*m+1)) (singleLabel i) h := by
      rw [P.jdHfieldCharacter,hpm,hfield]
    _=P.jdJ.character (P.jdIota (-1)*y) (singleLabel i) h :=
      (congrArg (fun c : Irr P.jdH => c h) hchar).symm
    _=_ := congrArg (fun c : Irr P.jdH => c h) hcomponent

include htOne hy6 hOpposition hFieldProjection in
 theorem original_parent_not_fixed (hresidue : P.p%12=5 ∨ P.p%12=7) (i : SingleIndex) :
    ¬ ∀ h : P.jdH, P.jdJ.character (P.jdIota P.jdT*P.jdY) (singleLabel i) (P.jdFieldH h)=
      P.jdJ.character (P.jdIota P.jdT*P.jdY) (singleLabel i) h := by
  intro hf
  have he : P.jdJ.character (P.jdIota P.jdT*P.jdY) (component (singleLabel i))=
      P.jdJ.character (P.jdIota P.jdT*P.jdY) (singleLabel i) := by
    apply Irr.ext
    intro h
    rw [← original_field_exchanges_parent P htOne hy6 oppositionWeyl hOpposition
      fieldWeyl hFieldProjection hresidue i h]
    exact hf h
  exact single_moved i (P.jdHJ he)

include htOne hy6 hOpposition hFieldProjection in
 theorem original_descended_parent_not_fixed
    {D : Type} [Group D] (pi : P.jdH →* D) (phiD : MulAut D)
    (hsquare : ∀ h, pi (P.jdFieldH h)=phiD (pi h))
    (hresidue : P.p%12=5 ∨ P.p%12=7) (i : SingleIndex)
    (chiD : OrdinaryIrreducibleCharacter D)
    (htrace : ∀ h, chiD.character (pi h)=
      P.jdJ.character (P.jdIota P.jdT*P.jdY) (singleLabel i) h) :
    ¬ ∀ d : D, chiD.character (phiD d)=chiD.character d := by
  intro hf
  apply original_parent_not_fixed P htOne hy6 oppositionWeyl hOpposition
    fieldWeyl hFieldProjection hresidue i
  intro h
  rw [← htrace,hsquare,hf,htrace]

#check original_field_exchanges_parent
#check original_parent_not_fixed
#check original_descended_parent_not_fixed
end Feit.E7OrderSixOriginalExchangedParentR49
