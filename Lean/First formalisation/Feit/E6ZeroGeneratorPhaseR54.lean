import Feit.E6ZeroUpperReturnR54
import Feit.CyclicNormReturnExponent

/-! Original ZERO EZ6-2 phase selection at the actual relative cyclotomic
generator. The split quotient may have an additional graph generator: no
cyclicity of the whole group quotient is assumed. The phase is chosen from
the SAME upper character's actual return. Split/twisted group powers are
the internal original geometry, and the return's trivial restrictions are
the upstream UpperReturn output. All-coefficient/common-lower matching is
a separate subsequent application of the retained cocycle theorem. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroGeneratorPhaseR54

variable (a : ℕ) {B p : ℕ} [NeZero B] [NeZero p]
    {zeta : cyclotomicClosure} (hzeta : IsPrimitiveRoot zeta (B * 2 ^ a))
    (hfour : 4 ∣ B) (hp : Odd p) (hBp : B.Coprime p)

/-- The actual return scalar determines one root power. This is a direct
application of the retained primitive-root and literal generator-ratio
identities, not a prescribed phase or a cyclic quotient assumption. -/
theorem phase_of_power (v : ℂˣ) (hv : v ^ (2 ^ a) = 1) :
    ∃ j : Fin (2 ^ a), v =
      CyclotomicKummerCocycle.complexRatio
        (CyclicNormReturnExponent.rootUnit a hzeta ^ j.val)
        (CyclicNormGeneratorLift.generator a hfour hp hBp).val := by
  have hroot : IsPrimitiveRoot ((zeta : ℂ) ^ B) (2 ^ a) := by
    have h := hzeta.pow_of_dvd (NeZero.ne B) (dvd_mul_right B (2 ^ a))
    have h' : IsPrimitiveRoot (zeta ^ B) (2 ^ a) := by
      simpa only [Nat.mul_div_cancel_left _ (NeZero.pos B)] using h
    exact h'.map_of_injective (f := cyclotomicClosure.subtype) Subtype.val_injective
  obtain ⟨j, hj, he⟩ := hroot.eq_pow_of_pow_eq_one
    (congrArg (fun z : ℂˣ => (z : ℂ)) hv)
  refine ⟨⟨j, hj⟩, ?_⟩
  apply Units.ext
  exact he.symm.trans
    (CyclicNormReturnExponent.generator_complexRatio a hzeta hfour hp hBp j).symm

variable {A : Type*} [Group A] [Finite A]
    (N : Subgroup A) [N.Normal] (theta : Irr N) (X : CharacterExtensions N theta)
    (htheta : theta.field ≤ cyclotomicField (B * p))
    (hA : BrauerRealisationInput A)

/-- Split type: choose the phase from the SAME X after its actual field
power lies in the odd middle killed by its upstream return. -/
theorem split_phase (M : Subgroup A) (g : A)
    (hkill : ∀ b : M,
      CyclicNormExtensionReturns.returnLine N theta X (cyclotomicField (B * p))
        ((CyclicNormGeneratorLift.base_le a).trans (CyclicNormGeneratorLift.ambient_le a))
        htheta hA (CyclicNormGeneratorLift.generator a hfour hp hBp)
        (QuotientGroup.mk' N (b : A)) = 1)
    (hpower : g ^ (2 ^ a) ∈ M) :
    ∃ j : Fin (2 ^ a),
      CyclicNormExtensionReturns.returnLine N theta X (cyclotomicField (B * p))
        ((CyclicNormGeneratorLift.base_le a).trans (CyclicNormGeneratorLift.ambient_le a))
        htheta hA (CyclicNormGeneratorLift.generator a hfour hp hBp)
        (QuotientGroup.mk' N g) =
      CyclotomicKummerCocycle.complexRatio
        (CyclicNormReturnExponent.rootUnit a hzeta ^ j.val)
        (CyclicNormGeneratorLift.generator a hfour hp hBp).val := by
  apply phase_of_power a hzeta hfour hp hBp
  exact E6ZeroUpperReturnR54.split_power N M _ hkill g (2 ^ a) hpower

/-- Twisted type: the graph power and odd-middle power of the SAME field
element give the phase, retaining the actual graph relation. -/
theorem twisted_phase (M : Subgroup A) (g gamma : A) (m : ℕ) (hm : Odd m)
    (hkill : ∀ b : M,
      CyclicNormExtensionReturns.returnLine N theta X (cyclotomicField (B * p))
        ((CyclicNormGeneratorLift.base_le a).trans (CyclicNormGeneratorLift.ambient_le a))
        htheta hA (CyclicNormGeneratorLift.generator a hfour hp hBp)
        (QuotientGroup.mk' N (b : A)) = 1)
    (hpower : g ^ (m * 2 ^ a) = gamma)
    (hgamma :
      CyclicNormExtensionReturns.returnLine N theta X (cyclotomicField (B * p))
        ((CyclicNormGeneratorLift.base_le a).trans (CyclicNormGeneratorLift.ambient_le a))
        htheta hA (CyclicNormGeneratorLift.generator a hfour hp hBp)
        (QuotientGroup.mk' N gamma) = 1)
    (hmiddle : g ^ (2 * 2 ^ a) ∈ M) :
    ∃ j : Fin (2 ^ a),
      CyclicNormExtensionReturns.returnLine N theta X (cyclotomicField (B * p))
        ((CyclicNormGeneratorLift.base_le a).trans (CyclicNormGeneratorLift.ambient_le a))
        htheta hA (CyclicNormGeneratorLift.generator a hfour hp hBp)
        (QuotientGroup.mk' N g) =
      CyclotomicKummerCocycle.complexRatio
        (CyclicNormReturnExponent.rootUnit a hzeta ^ j.val)
        (CyclicNormGeneratorLift.generator a hfour hp hBp).val := by
  apply phase_of_power a hzeta hfour hp hBp
  exact E6ZeroUpperReturnR54.twisted_power N M _ hkill g gamma m (2 ^ a)
    hm hpower hgamma hmiddle

end Feit.E6ZeroGeneratorPhaseR54
