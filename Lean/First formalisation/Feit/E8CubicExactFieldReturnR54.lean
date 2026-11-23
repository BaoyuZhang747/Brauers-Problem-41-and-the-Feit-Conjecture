import Feit.E8CubicOriginalUpperReturnR51
import Feit.FiniteCyclicReturnKernel
import Feit.UniqueSelectedIrrR2

/-! Exact field/return glue for the SAME normalized cubic extension.
The actual quotient generator detects the entire return line. Its kernel
is therefore the fixing group of the actual character field. The already
derived phase and residual root modulus give an upper field bound; genuine
local phase or residual movement gives noncontainment in a proposed field.
No conductor equality, support conclusion or nonvanishing character value
is assumed. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace Feit.E8CubicExactFieldReturnR54
open E8CubicOriginalPhaseR51 E8CubicOriginalLeastConductorR51
  E8CubicOriginalUpperReturnR51 CyclicNormExtensionReturns CyclotomicKummerCocycle

variable {A : Type*} [Group A] [Finite A]
  (N : Subgroup A) [N.Normal] (theta : Irr N) (X : CharacterExtensions N theta)
  (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure)
  (htheta : theta.field ≤ K) (hA : BrauerRealisationInput A) (g : A)
  (hgen : ∀ q : A ⧸ N, q ∈ Subgroup.zpowers (QuotientGroup.mk' N g))

include hgen

/-- The scalar at the actual quotient generator detects the SAME X field. -/
theorem scalar_return_eq_one_iff_fixes_field
    (sigma : (IntermediateField.restrict hK).fixingSubgroup) :
    scalarReturn N theta X K hK htheta hA g sigma = 1 ↔
      FixesFieldInCyclotomicClosure X.val.field sigma.val := by
  have htop : Subgroup.zpowers (QuotientGroup.mk' N g) = ⊤ :=
    top_unique (fun q _ => hgen q)
  rw [← FiniteCyclicReturnKernel.returnLine_eq_one_iff N theta X K hK htheta hA sigma,
    FiniteCyclicReturnKernel.line_eq_one_iff_generator _ htop]
  constructor
  · intro hs
    apply Units.ext
    have hv := congrArg (fun z : cyclotomicClosureˣ => ((z : cyclotomicClosure) : ℂ)) hs
    simpa only [scalarReturn, LinearCharacterGalois.closure_coe,
      Units.val_one, IntermediateField.coe_one] using hv
  · intro hs
    apply Units.ext
    apply Subtype.ext
    simp only [scalarReturn, LinearCharacterGalois.closure_coe, hs,
      Units.val_one, IntermediateField.coe_one]

/-- Triviality of both actual phase components gives the exact field bound. -/
theorem field_le_of_phase
    (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L]
    (hL : L ≤ cyclotomicClosure) (hKL : K ≤ L)
    (alpha : cyclotomicClosureˣ) (halpha : ((alpha : cyclotomicClosure) : ℂ) ∈ L)
    (b : (IntermediateField.restrict hK).fixingSubgroup →* cyclotomicClosureˣ)
    (hphase : ∀ sigma, scalarReturn N theta X K hK htheta hA g sigma =
      ratio alpha sigma.val * b sigma)
    (m : ℕ) (hmod : RootModulus K hK b m) (hmL : cyclotomicField m ≤ L) :
    X.val.field ≤ L := by
  apply (Irr.field_le_iff_galois_fixed_numberField_r2 hA X.val L hL).mpr
  intro sigma
  let delta := baseFixing K L hK hL hKL sigma
  have hb : b delta = 1 :=
    original_residual_trivial_on_lower_field K L hK hL hKL b m hmod hmL sigma
  have ha : delta.val (alpha : cyclotomicClosure) = alpha :=
    (IntermediateField.mem_fixingSubgroup_iff _ sigma.val).mp sigma.property _
      ((IntermediateField.mem_restrict hL _).mpr halpha)
  have hr : ratio alpha delta.val = 1 := by
    apply Units.ext
    rw [ratio_val, ha, div_self alpha.ne_zero, Units.val_one]
  have hs : scalarReturn N theta X K hK htheta hA g delta = 1 := by
    rw [hphase, hr, hb, mul_one]
  have hfix := (scalar_return_eq_one_iff_fixes_field
    N theta X K hK htheta hA g hgen delta).mp hs
  exact (Irr.galoisConjugate_eq_self_iff hA sigma.val X.val).mpr hfix

/-- Root-order data and the derived residual modulus give an actual
cyclotomic upper bound, without assuming the conductor. -/
theorem field_le_cyclotomic_of_phase
    (d : ℕ) (hd : 0 < d) (hKd : K ≤ cyclotomicField d)
    (alpha : cyclotomicClosureˣ) (halpha : alpha ^ d = 1)
    (b : (IntermediateField.restrict hK).fixingSubgroup →* cyclotomicClosureˣ)
    (hphase : ∀ sigma, scalarReturn N theta X K hK htheta hA g sigma =
      ratio alpha sigma.val * b sigma)
    (m : ℕ) (hmod : RootModulus K hK b m) (hmd : m ∣ d) :
    X.val.field ≤ cyclotomicField d := by
  letI : NeZero d := ⟨hd.ne'⟩
  apply field_le_of_phase N theta X K hK htheta hA g hgen
    (cyclotomicField d) (cyclotomicField_le_closure hd) hKd alpha
    (mem_cyclotomicField_of_pow_eq_one (show ((alpha : cyclotomicClosure) : ℂ) ^ d = 1 from
      congrArg (fun z : cyclotomicClosureˣ => ((z : cyclotomicClosure) : ℂ)) halpha))
    b hphase m hmod
  exact cyclotomicField_le_of_dvd hmd

/-- Any actual nontrivial generator return obstructs containment of the
SAME X field in a field fixed by the same coefficient automorphism. -/
theorem field_not_le_of_return
    (L : IntermediateField ℚ ℂ)
    (sigma : (IntermediateField.restrict hK).fixingSubgroup)
    (hfix : FixesFieldInCyclotomicClosure L sigma.val)
    (hne : scalarReturn N theta X K hK htheta hA g sigma ≠ 1) :
    ¬ X.val.field ≤ L := by
  intro hXL
  apply hne
  exact (scalar_return_eq_one_iff_fixes_field
    N theta X K hK htheta hA g hgen sigma).mpr
      (fun z hz => hfix z (hXL hz))

/-- The pure ternary witness moves alpha while killing the SAME residual. -/
theorem field_not_le_of_phase_move
    (L : IntermediateField ℚ ℂ)
    (alpha : cyclotomicClosureˣ)
    (b : (IntermediateField.restrict hK).fixingSubgroup →* cyclotomicClosureˣ)
    (hphase : ∀ sigma, scalarReturn N theta X K hK htheta hA g sigma =
      ratio alpha sigma.val * b sigma)
    (sigma : (IntermediateField.restrict hK).fixingSubgroup)
    (hfix : FixesFieldInCyclotomicClosure L sigma.val)
    (hmove : sigma.val (alpha : cyclotomicClosure) ≠ alpha) (hb : b sigma = 1) :
    ¬ X.val.field ≤ L := by
  apply field_not_le_of_return N theta X K hK htheta hA g hgen L sigma hfix
  intro hs
  rw [hphase, hb, mul_one] at hs
  have hr := congrArg Units.val hs
  rw [ratio_val, Units.val_one] at hr
  exact hmove ((div_eq_one_iff_eq alpha.ne_zero).mp hr)

/-- The support-prime witness fixes alpha but moves the SAME residual. -/
theorem field_not_le_of_residual_move
    (L : IntermediateField ℚ ℂ)
    (alpha : cyclotomicClosureˣ)
    (b : (IntermediateField.restrict hK).fixingSubgroup →* cyclotomicClosureˣ)
    (hphase : ∀ sigma, scalarReturn N theta X K hK htheta hA g sigma =
      ratio alpha sigma.val * b sigma)
    (sigma : (IntermediateField.restrict hK).fixingSubgroup)
    (hfix : FixesFieldInCyclotomicClosure L sigma.val)
    (halpha : sigma.val (alpha : cyclotomicClosure) = alpha) (hb : b sigma ≠ 1) :
    ¬ X.val.field ≤ L := by
  apply field_not_le_of_return N theta X K hK htheta hA g hgen L sigma hfix
  have hr : ratio alpha sigma.val = 1 := by
    apply Units.ext
    rw [ratio_val, halpha, div_self alpha.ne_zero, Units.val_one]
  simpa only [hphase, hr, one_mul] using hb

end Feit.E8CubicExactFieldReturnR54
