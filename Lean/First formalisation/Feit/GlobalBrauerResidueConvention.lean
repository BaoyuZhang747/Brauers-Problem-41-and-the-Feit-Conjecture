import Feit.PrimeLocalSplittingExistence
import Feit.NumberFieldPrimitiveRootUnit
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! A genuine global residue convention on all complex algebraic integers.
The maximal ideal above ell is constructed by integral lying over. Its residue
field's algebraic closure supplies the modular field, and actual reduction
forces the inverse on every prime-to-ell root group. No character, basic-set
or detector conclusion is part of this construction.
-/

noncomputable section
namespace Feit
open NumberField

structure GlobalBrauerResidueConvention (ℓ : ℕ) where
  ideal : Ideal (𝓞 ℂ)
  maximal : ideal.IsMaximal
  liesOver : ideal.LiesOver (Ideal.span {(ℓ : ℤ)})

namespace GlobalBrauerResidueConvention

variable {ℓ : ℕ}

instance (C : GlobalBrauerResidueConvention ℓ) : C.ideal.IsMaximal := C.maximal
instance (C : GlobalBrauerResidueConvention ℓ) :
    C.ideal.LiesOver (Ideal.span {(ℓ : ℤ)}) := C.liesOver

theorem nonempty (ℓ : ℕ) [Fact ℓ.Prime] : Nonempty (GlobalBrauerResidueConvention ℓ) := by
  let : CharZero (𝓞 ℂ) := ⟨by
    intro m n h
    apply Nat.cast_injective (R := ℂ)
    exact congrArg (fun z : 𝓞 ℂ => (z : ℂ)) h⟩
  obtain ⟨M, hM, hMo⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 ℂ) (Ideal.span {(ℓ : ℤ)})
  exact ⟨⟨M, hM, hMo⟩⟩

def choose (ℓ : ℕ) [Fact ℓ.Prime] : GlobalBrauerResidueConvention ℓ :=
  Classical.choice (nonempty ℓ)

instance quotientField (C : GlobalBrauerResidueConvention ℓ) :
    Field (𝓞 ℂ ⧸ C.ideal) := Ideal.Quotient.field C.ideal

abbrev field (C : GlobalBrauerResidueConvention ℓ) :=
  AlgebraicClosure (𝓞 ℂ ⧸ C.ideal)

instance residueCharacteristic (C : GlobalBrauerResidueConvention ℓ) [Fact ℓ.Prime] :
    CharP (𝓞 ℂ ⧸ C.ideal) ℓ := by
  apply (CharP.charP_iff_prime_eq_zero (Fact.out : ℓ.Prime)).2
  have hm : (ℓ : 𝓞 ℂ) ∈ C.ideal :=
    NumberFieldModularSystem.rational_prime_mem ℂ C.ideal
  simpa only [map_natCast] using (Ideal.Quotient.eq_zero_iff_mem.mpr hm)

instance characteristic (C : GlobalBrauerResidueConvention ℓ) [Fact ℓ.Prime] :
    CharP C.field ℓ := inferInstanceAs (CharP (AlgebraicClosure (𝓞 ℂ ⧸ C.ideal)) ℓ)

instance integralAlgebra (C : GlobalBrauerResidueConvention ℓ) : Algebra (𝓞 ℂ) C.field :=
  ((algebraMap (𝓞 ℂ ⧸ C.ideal) C.field).comp (Ideal.Quotient.mk C.ideal)).toAlgebra

def reduction (C : GlobalBrauerResidueConvention ℓ) : 𝓞 ℂ →+* C.field :=
  algebraMap (𝓞 ℂ) C.field

@[simp] theorem reduction_eq_zero_iff (C : GlobalBrauerResidueConvention ℓ)
    (z : 𝓞 ℂ) : C.reduction z = 0 ↔ z ∈ C.ideal := by
  change algebraMap (𝓞 ℂ ⧸ C.ideal) C.field (Ideal.Quotient.mk C.ideal z) = 0 ↔ _
  rw [map_eq_zero_iff _ (algebraMap (𝓞 ℂ ⧸ C.ideal) C.field).injective]
  exact Ideal.Quotient.eq_zero_iff_mem

theorem reduction_kernel (C : GlobalBrauerResidueConvention ℓ) :
    RingHom.ker C.reduction = C.ideal := by
  ext z
  exact C.reduction_eq_zero_iff z

/-- The actual fixed reduction map uniquely determines every relevant root lift. -/
theorem rootLift (C : GlobalBrauerResidueConvention ℓ) [Fact ℓ.Prime]
    (n : ℕ) (hn : ¬ ℓ ∣ n) : CompatibleResidueRootLift (𝓞 ℂ) C.field n := by
  let : NeZero n := ⟨by intro hz; apply hn; simp [hz]⟩
  have hroot := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  have hn' : (n : C.field) ≠ 0 :=
    fun h => hn ((CharP.cast_eq_zero_iff C.field ℓ n).mp h)
  exact CompatibleResidueRootLift.of_primitiveRoot hn'
    (NumberFieldPrimitiveRootUnit.integerUnit hroot)
    (NumberFieldPrimitiveRootUnit.integerUnit_primitive hroot)

theorem primeRegularRootLift (C : GlobalBrauerResidueConvention ℓ) [Fact ℓ.Prime]
    (G : Type) [Group G] [Finite G] :
    CompatibleResidueRootLift (𝓞 ℂ) C.field (primeRegularExponent ℓ G) :=
  C.rootLift _ (Nat.not_dvd_ordCompl (Fact.out : ℓ.Prime) Nat.card_pos.ne')

end GlobalBrauerResidueConvention
end Feit
