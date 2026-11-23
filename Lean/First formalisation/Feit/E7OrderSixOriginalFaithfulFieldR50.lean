import Feit.E7OrderSixOriginalFamilyInputsR48
import Feit.E7OrderSixMovedJordanR48

/-! The SAME faithful other-form parameter returns after the positive field
power and its rational opposition. The scalar law t^p=eps*t is the original
positive-torus coordinate, not a character-fixity premise. The actual moving
single-label uniform projection remains explicit; the component-fixed paired
projection is not used. No Jordan or root theory is reconstructed. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixOriginalFaithfulFieldR50
open E7OrderSixOriginalFamilyInputsR48 E7OrderSixOriginalLabelsR48
open E7OrderSixMovedScalarR48 E7OrderSixSelectedJordanR47

variable {N : Type} [Group N] [Fintype N]
  (P : FamilySource N FactorFixedLabel component)
  (hEpsF : P.jdSigma P.jdEps=P.jdEps)
  (hy6 : P.jdY^6=P.jdIota P.jdEps)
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

include hEpsF hy6 hOpposition hFieldProjection in
 theorem original_fixed_parameter_character
    (hresidue : P.p%12=5 ∨ P.p%12=7)
    (hpositive : P.jdT^P.p=P.jdEps*P.jdT)
    (i : SingleIndex) (h : P.jdH) :
    P.jdJ.character (P.jdIota P.jdT*P.jdY) (singleLabel i) (P.jdFieldH h)=
      P.jdJ.character (P.jdIota P.jdT*P.jdY) (P.jdFieldLabel (singleLabel i)) h := by
  let s := P.jdIota P.jdT*P.jdY
  obtain ⟨m,hm⟩ := P.hodd
  have hpm : P.p=2*m+1 := by omega
  have hn : (2*m+1).Coprime 12 := hpm ▸ P.hp12
  have hs : scalarSign P.jdEps (2*m+1)=P.jdEps := by
    rcases hresidue with hh|hh <;> simp [scalarSign,← hpm,hh]
  have htEven : P.jdT^(2*m)=P.jdEps := by
    have hmul : P.jdT^(2*m)*P.jdT=P.jdEps*P.jdT := by
      simpa only [hpm,pow_succ] using hpositive
    exact mul_right_cancel hmul
  have hc : scalarSign P.jdEps (2*m+1)*P.jdT^(2*m)=1 := by
    rw [hs,htEven]
    simpa only [pow_two] using P.jdHeps
  obtain ⟨_,hg,hpower⟩ := original_moved_lift_power
    P.jdIota P.jdHcentral P.jdSigma P.jdF P.jdT P.jdEps P.jdHeps hEpsF P.jdHt
    P.jdY P.jdU0 P.jdHy12 hy6 P.jdHu P.jdHuF m hn
  rw [hc,map_one,one_mul] at hpower
  have hlabel := selected_label_fixed P.jdIota P.jdSigma P.jdF s P.jdM P.jdJ m
    (selectedOpposition P.jdU0 (2*m+1)) (oppositionWeyl i m) (singleLabel i)
    (hOpposition i m hn)
  have hfield : P.jdFieldLabel (singleLabel i)=singleLabel i := by
    apply P.jdJ.projection_injective
    funext v
    exact (hFieldProjection i v).trans (P.jdJ.projection_class (singleLabel i) v (fieldWeyl i))
  have hchar := P.jdJ.conjugation_character (s^(2*m+1))
    (selectedOpposition P.jdU0 (2*m+1)) hg (singleLabel i)
  rw [hpower,hlabel] at hchar
  calc
    _=P.jdJ.character (s^(2*m+1)) (singleLabel i) h := by
      rw [P.jdHfieldCharacter,hpm,hfield]
    _=P.jdJ.character s (singleLabel i) h :=
      (congrArg (fun c : Irr P.jdH => c h) hchar).symm
    _=_ := by rw [hfield]

include hEpsF hy6 hOpposition hFieldProjection in
 theorem original_parent_field_fixed
    (hresidue : P.p%12=5 ∨ P.p%12=7)
    (hpositive : P.jdT^P.p=P.jdEps*P.jdT)
    (i : SingleIndex) (h : P.jdH) :
    P.jdJ.character (P.jdIota P.jdT*P.jdY) (singleLabel i) (P.jdFieldH h)=
      P.jdJ.character (P.jdIota P.jdT*P.jdY) (singleLabel i) h := by
  exact E7OrderSixMovedJordanR48.original_moved_field_parent
    P.jdIota P.jdSigma P.jdF P.jdT P.jdY P.jdM P.jdJ (singleLabel i)
    P.jdFieldH P.jdFieldLabel (fieldWeyl i)
    (original_fixed_parameter_character P hEpsF hy6 oppositionWeyl hOpposition
      fieldWeyl hFieldProjection hresidue hpositive i)
    (hFieldProjection i) h

set_option pp.maxSteps 20000 in
#check original_fixed_parameter_character
set_option pp.maxSteps 20000 in
#check original_parent_field_fixed
end Feit.E7OrderSixOriginalFaithfulFieldR50
