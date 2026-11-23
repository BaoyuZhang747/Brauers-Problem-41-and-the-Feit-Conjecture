import Feit.SkewLeviCompactSupportR8
import Feit.TensorCharacterNormalization

/-! The dimension-shift sign is applied to the actual quotient virtual
character. An exact signed normal contraction then gives pairing one.
Integral values belong to every character field; neither rational
realizability nor a selected multiplicity is supplied as an input. -/
noncomputable section
namespace Feit.SkewLeviSignedVirtualR8
open ClassicalCompactSupportInterfaceR8 VirtualDiagonalCentralizer OddDualityFiberGeometryR2
variable {k : Type} [Field k] {p : ℕ}
  (C : PublishedCompactSupport k p) (X : Geometry k) (ell : CoefficientPrime p)
  {A : Type} [Group A] [Finite A] (N B : Subgroup A) [N.Normal]
  (hC : centralizer N ≤ B)
  (action : OddDualityFiberGeometryR2.Ambient N B →* CategoryTheory.Aut X.obj)
  (hdiag : ∀ c : centralizer N, action (diagonalInclusion N B hC c)=1)
  (s : ℕ)

def signedVirtual : VirtualCharacter (VirtualDiagonalCentralizer.Quotient N B hC) :=
  ((-1:ℤ)^s) • SkewLeviCompactSupportR8.quotientVirtual C X ell N B hC action hdiag

theorem signed_values (q : VirtualDiagonalCentralizer.Quotient N B hC) :
    VirtualCharacter.character (signedVirtual C X ell N B hC action hdiag s) q=
      (-1:ℂ)^s * VirtualCharacter.character
        (SkewLeviCompactSupportR8.quotientVirtual C X ell N B hC action hdiag) q := by
  simp only [signedVirtual,VirtualCharacter.character_zsmul,Pi.smul_apply,
    zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]

theorem signed_integer [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hInt : IntegerTraceInput C) (q : VirtualDiagonalCentralizer.Quotient N B hC) :
    ∃ z : ℤ, VirtualCharacter.character (signedVirtual C X ell N B hC action hdiag s) q=(z:ℂ) := by
  obtain ⟨z,hz⟩ := SkewLeviCompactSupportR8.quotient_integer C X ell N B hC action hdiag hp hInt q
  refine ⟨(-1:ℤ)^s*z,?_⟩
  rw [signed_values,hz]
  simp

theorem signed_field [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hInt : IntegerTraceInput C) (K : Subfield ℂ)
    (q : VirtualDiagonalCentralizer.Quotient N B hC) :
    VirtualCharacter.character (signedVirtual C X ell N B hC action hdiag s) q∈K := by
  obtain ⟨z,hz⟩ := signed_integer C X ell N B hC action hdiag s hp hInt q
  rw [hz]
  exact K.intCast_mem z

theorem normal_pairing_one (chi : Irr N) (beta : Irr (N ⊓ B : Subgroup A))
    (hcontract : FiniteBimoduleContractionR8.contract
      (fun x => eulerTrace C X ell action (normalInclusion N B x)) (beta: _ → ℂ)=
      fun n => (-1:ℂ)^s*chi n) :
    characterInnerProduct (fun n : normal N B => theta N B chi beta n)
      (fun n => VirtualCharacter.character (signedVirtual C X ell N B hC action hdiag s)
        (quotientMap N B hC n.val))=1 := by
  simp only [signed_values]
  rw [characterInnerProduct_const_mul_right]
  have hc : FiniteBimoduleContractionR8.contract
      (fun x => eulerTrace C X ell action (normalInclusion N B x)) (beta: _ → ℂ)=
      fun n => (((-1:ℤ)^s:ℤ):ℂ)*chi n := by simpa using hcontract
  rw [SkewLeviCompactSupportR8.normal_signed_pairing C X ell N B hC action hdiag
    chi beta ((-1:ℤ)^s) hc]
  simp only [Int.cast_pow,Int.cast_neg,Int.cast_one]
  rw [←mul_pow]
  norm_num

end Feit.SkewLeviSignedVirtualR8
