import Feit.G2IsolatedRationalInversionR30
import Feit.G2OriginalIsolatedOddR29
import Feit.TorusFourierCoefficientFieldR3
import Mathlib.GroupTheory.Exponent

/-! The nonsplit A2 Jordan calculation for the SAME original isolated series.
The source dictionary contains the canonical Jordan family, its actual label
transports, the published SV Corollary 5.1 criterion, and the separate raw
ordinary-isogeny covariance. Rationality and field invariance are outputs.
Distinct type-A degrees prove fixed labels; this is an explicit proof variation
of the manuscript's partition argument. No assertion is made about the total
family away from the original rational class and its ordinary-field image. -/
set_option Elab.async false
noncomputable section
namespace Feit.G2IsolatedJordanAdapterR30
open LangFixedTransporterR3 G2IsolatedRationalInversionR30

def unitaryDegree (q : ℕ) (i : Fin 3) : ℕ :=
  if i = 0 then 1 else if i = 1 then q * (q - 1) else q ^ 3

private theorem degree_injective (q : ℕ) (hq : 2 ≤ q) :
    Function.Injective (unitaryDegree q) := by
  have hmid : 1 < q * (q - 1) := by
    have hsub : 1 ≤ q - 1 := by omega
    have hm := Nat.mul_le_mul hq hsub
    omega
  have hmidtop : q * (q - 1) < q * q :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hcube : q * q ≤ q ^ 3 := by
    have hm := Nat.mul_le_mul_left (q * q) (show 1 ≤ q by omega)
    simpa only [mul_one, pow_succ, pow_two, pow_zero, one_mul] using hm
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    norm_num [unitaryDegree] at hij ⊢ <;> omega

/-- Exact action on all roots of the common finite-group exponent. -/
def RootPower (m : ℕ) (tau : ℂ ≃ₐ[ℚ] ℂ) (r : ℕ) : Prop :=
  ∀ z : ℂ, z ^ m = 1 → tau z = z ^ r

/-- The standard source facts are interpreted on the SAME canonical Jordan
family, with partitions (3),(2,1),(1^3). Only the original class and its field
image are used. Degree preservation is the actual transport's preservation
of unipotent character degree, after the precise type-A degree dictionary.
The SV criterion keeps both conjugacy and label compatibility hypotheses. -/
structure JordanSource {T D : Type*} [Group T] [Group D]
    (s : D) (phi : MulAut T) (q : ℕ) where
  character : D → Fin 3 → Irr T
  injective : Function.Injective (character s)
  common_exponent : Monoid.exponent T = Monoid.exponent D
  conjugationLabel : D → D → Equiv.Perm (Fin 3)
  coefficientLabel : (ℂ ≃ₐ[ℚ] ℂ) → Equiv.Perm (Fin 3)
  fieldParameter : D
  fieldLabel : Equiv.Perm (Fin 3)
  conjugation_degree : ∀ t w, w * s * w⁻¹ = t → ∀ i,
    unitaryDegree q (conjugationLabel t w i) = unitaryDegree q i
  coefficient_degree : ∀ tau i,
    unitaryDegree q (coefficientLabel tau i) = unitaryDegree q i
  field_degree : ∀ i, unitaryDegree q (fieldLabel i) = unitaryDegree q i
  conjugation_character : ∀ t w, w * s * w⁻¹ = t → ∀ i,
    character t (conjugationLabel t w i) = character s i
  ordinary_covariance : ∀ i g,
    character s i g = character fieldParameter (fieldLabel i) (phi.symm g)
  fieldPower : ℕ
  fieldPower_coprime : Nat.Coprime fieldPower 3
  sv_criterion : ∀ i,
    (∀ tau : ℂ ≃ₐ[ℚ] ℂ, ∃ r : ℕ,
      Nat.Coprime r (Monoid.exponent T) ∧ RootPower (Monoid.exponent T) tau r ∧
      (∃ w : D, w * s * w⁻¹ = s ^ r) ∧
      ∀ w : D, w * s * w⁻¹ = s ^ r →
        conjugationLabel (s ^ r) w i = coefficientLabel tau i) →
    (character s i).field ≤ ⊥

theorem field_le_bot {T D : Type*} [Group T] [Finite T] [Group D]
    (s : D) (hs : orderOf s = 3) (phi : MulAut T) (q : ℕ) (hq : 2 ≤ q)
    (J : JordanSource s phi q) (w : D) (hw : w * s * w⁻¹ = s⁻¹) (i : Fin 3) :
    (J.character s i).field ≤ ⊥ := by
  apply J.sv_criterion i
  intro tau
  have hm : 0 < Monoid.exponent T :=
    Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  obtain ⟨r, _hrlt, hr, hroot⟩ :=
    TorusFourierCoefficientFieldR3.exists_root_power_action hm
      (Complex.isPrimitiveRoot_exp (Monoid.exponent T) hm.ne') tau
  have hdiv : 3 ∣ Monoid.exponent T := by
    rw [J.common_exponent, ← hs]
    exact Monoid.order_dvd_exponent s
  have hr3 : Nat.Coprime r 3 := hr.of_dvd_right hdiv
  refine ⟨r, hr, hroot, power_conjugator s hs w hw r hr3, ?_⟩
  intro u hu
  exact (degree_injective q hq (J.conjugation_degree (s ^ r) u hu i)).trans
    (degree_injective q hq (J.coefficient_degree tau i)).symm

theorem field_invariant {T D : Type*} [Group T] [Group D]
    (s : D) (hs : orderOf s = 3) (phi : MulAut T) (q : ℕ) (hq : 2 ≤ q)
    (J : JordanSource s phi q) (w : D) (hw : w * s * w⁻¹ = s⁻¹)
    (hparameter : ∃ v : D, v * (s ^ J.fieldPower) * v⁻¹ = J.fieldParameter) :
    ∀ i g, J.character s i (phi g) = J.character s i g := by
  obtain ⟨u, hu⟩ := power_conjugator s hs w hw J.fieldPower J.fieldPower_coprime
  obtain ⟨v, hv⟩ := hparameter
  have huv : (v * u) * s * (v * u)⁻¹ = J.fieldParameter := by
    calc
      (v * u) * s * (v * u)⁻¹ = v * (u * s * u⁻¹) * v⁻¹ := by group
      _ = J.fieldParameter := by rw [hu, hv]
  intro i g
  have hconj : J.conjugationLabel J.fieldParameter (v * u) i = i :=
    degree_injective q hq (J.conjugation_degree J.fieldParameter (v * u) huv i)
  have hfield : J.fieldLabel i = i := degree_injective q hq (J.field_degree i)
  have hchar : J.character J.fieldParameter i = J.character s i := by
    simpa only [hconj] using J.conjugation_character J.fieldParameter (v * u) huv i
  calc
    J.character s i (phi g) =
        J.character J.fieldParameter (J.fieldLabel i) (phi.symm (phi g)) :=
      J.ordinary_covariance i (phi g)
    _ = J.character s i g := by rw [phi.symm_apply_apply, hfield, hchar]

/-- The required rational inverter is constructed from the geometric one;
both desired character conditions are then derived on the original labels. -/
def recognition {T D : Type*} [Group T] [Finite T] [Group D]
    (F : MulAut D) (s : fixedSubgroup F) (hs : orderOf s = 3)
    (phi : MulAut T) (q : ℕ) (hq : 2 ≤ q) (J : JordanSource s phi q)
    (w : D) (hw : w * (s : D) * w⁻¹ = (s : D)⁻¹)
    (hLang : Function.Surjective (lang (centralizerFrobenius F s)))
    (hparameter : ∃ v : fixedSubgroup F,
      v * (s ^ J.fieldPower) * v⁻¹ = J.fieldParameter) :
    G2OriginalIsolatedOddR29.NonsplitJordanRecognition phi := by
  let v := Classical.choose (exists_rational_inverter F s w hw hLang)
  have hv := Classical.choose_spec (exists_rational_inverter F s w hw hLang)
  refine ⟨J.character s, J.injective, ?_, field_invariant s hs phi q hq J v hv hparameter⟩
  intro i g
  have hvfield : J.character s i g ∈ (J.character s i).field :=
    mem_characterField (J.character s i : T → ℂ) g
  have hvbot := field_le_bot s hs phi q hq J v hv i hvfield
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hvbot
  exact ⟨c, by simpa using hc.symm⟩

@[simp] theorem recognition_character {T D : Type*} [Group T] [Finite T] [Group D]
    (F : MulAut D) (s : fixedSubgroup F) (hs : orderOf s = 3)
    (phi : MulAut T) (q : ℕ) (hq : 2 ≤ q) (J : JordanSource s phi q)
    (w : D) (hw : w * (s : D) * w⁻¹ = (s : D)⁻¹)
    (hLang : Function.Surjective (lang (centralizerFrobenius F s)))
    (hparameter : ∃ v : fixedSubgroup F,
      v * (s ^ J.fieldPower) * v⁻¹ = J.fieldParameter) :
    (recognition F s hs phi q hq J w hw hLang hparameter).character = J.character s := rfl

end Feit.G2IsolatedJordanAdapterR30
