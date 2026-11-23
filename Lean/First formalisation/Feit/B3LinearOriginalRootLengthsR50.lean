import Feit.B3LinearOriginalHLNormalizationR50

/-! Literal B3 root-coordinate calculations for the original HL application.
The standard positive-root list, the normalizer section realizing these signed
permutations, and the index formula |U(w)|=q^(number of positive roots made
negative) remain precise original background inputs. No root-system or Coxeter
classification is reconstructed. All finite calculations use kernel decide. -/
set_option Elab.async false
namespace Feit.B3LinearOriginalRootLengthsR50

abbrev RootVector := Fin 3 → ℤ

def positiveRoot (i : Fin 9) : RootVector :=
  ![![1,0,0], ![0,1,0], ![0,0,1],
    ![1,-1,0], ![1,0,-1], ![0,1,-1],
    ![1,1,0], ![1,0,1], ![0,1,1]] i

def negative (v : RootVector) : Prop :=
  v 0 < 0 ∨ (v 0 = 0 ∧ v 1 < 0) ∨
    (v 0 = 0 ∧ v 1 = 0 ∧ v 2 < 0)

instance (v : RootVector) : Decidable (negative v) :=
  inferInstanceAs (Decidable (v 0 < 0 ∨ (v 0 = 0 ∧ v 1 < 0) ∨
    (v 0 = 0 ∧ v 1 = 0 ∧ v 2 < 0)))

def r (v : RootVector) : RootVector := ![-v 2, -v 1, -v 0]
def s1 (v : RootVector) : RootVector := ![v 1, v 0, v 2]
def s2 (v : RootVector) : RootVector := ![v 0, v 2, v 1]

def negativeCount (w : RootVector → RootVector) : ℕ :=
  (Finset.univ.filter fun i : Fin 9 => negative (w (positiveRoot i))).card

theorem original_positive_root_injective : Function.Injective positiveRoot := by
  decide

theorem original_positive_root_sign (i : Fin 9) :
    ¬ negative (positiveRoot i) ∧ negative (-positiveRoot i) := by
  fin_cases i <;> decide

theorem original_r_involution (v : RootVector) : r (r v) = v := by
  funext i
  fin_cases i <;> simp [r]

theorem original_r_s1 (v : RootVector) : r (s1 v) = s2 (r v) := by
  funext i
  fin_cases i <;> simp [r, s1, s2]

theorem original_r_s2 (v : RootVector) : r (s2 v) = s1 (r v) := by
  funext i
  fin_cases i <;> simp [r, s1, s2]

theorem original_HL_length_data :
    negativeCount s1 = 1 ∧ negativeCount s2 = 1 ∧
    negativeCount r = 6 ∧
    negativeCount (fun v => r (s1 v)) = 7 ∧
    negativeCount (fun v => r (s2 v)) = 7 := by
  decide

set_option pp.maxSteps 20000 in
#check original_positive_root_injective
set_option pp.maxSteps 20000 in
#check original_positive_root_sign
set_option pp.maxSteps 20000 in
#check original_r_involution
set_option pp.maxSteps 20000 in
#check original_r_s1
set_option pp.maxSteps 20000 in
#check original_r_s2
set_option pp.maxSteps 20000 in
#check original_HL_length_data
end Feit.B3LinearOriginalRootLengthsR50
