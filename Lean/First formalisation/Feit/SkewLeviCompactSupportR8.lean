import Feit.ClassicalCompactSupportInterfaceR8
import Feit.SkewLeviEulerVirtualR8

/-! The original finite fibre product acts on an actual separated finite-type
scheme. Its literal fixed published H_c representations supply the quotient
virtual character. Identity of the diagonal action is required as a scheme
automorphism, not inferred from trace or geometric-point fixedness.
Only the registered integral/ell-independent Euler clauses are used here.
The normal contraction comparison remains a separate geometric obligation. -/
noncomputable section
namespace Feit.SkewLeviCompactSupportR8
open ClassicalCompactSupportInterfaceR8 VirtualDiagonalCentralizer OddDualityFiberGeometryR2
variable {k : Type} [Field k] {p : ℕ}
  (C : PublishedCompactSupport k p) (X : Geometry k) (ell : CoefficientPrime p)
  {A : Type} [Group A] [Finite A] (N B : Subgroup A) [N.Normal]
  (hC : centralizer N ≤ B)
  (action : OddDualityFiberGeometryR2.Ambient N B →* CategoryTheory.Aut X.obj)
  (hdiag : ∀ c : centralizer N, action (diagonalInclusion N B hC c)=1)

include hdiag in
theorem degreewise_diagonal (i : ℕ) (c : centralizer N) :
    representation C X ell action i (diagonalInclusion N B hC c)=1 := by
  change C.automorphismRepresentation X ell i (action (diagonalInclusion N B hC c))=1
  rw [hdiag c, map_one]

def quotientVirtual : VirtualCharacter (VirtualDiagonalCentralizer.Quotient N B hC) :=
  SkewLeviEulerVirtualR8.quotient N B hC (C.dimension X ell)
    (representation C X ell action) (C.lastDegree X ell)
    (degreewise_diagonal C X ell N B hC action hdiag)

theorem quotient_values (g : OddDualityFiberGeometryR2.Ambient N B) :
    VirtualCharacter.character (quotientVirtual C X ell N B hC action hdiag)
      (quotientMap N B hC g)=eulerTrace C X ell action g := by
  exact SkewLeviEulerVirtualR8.quotient_values N B hC (C.dimension X ell)
    (representation C X ell action) (C.lastDegree X ell)
    (degreewise_diagonal C X ell N B hC action hdiag) g

theorem quotient_integer [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hInt : IntegerTraceInput C) :
    ∀ q, ∃ z : ℤ,
      VirtualCharacter.character (quotientVirtual C X ell N B hC action hdiag) q=(z:ℂ) := by
  intro q
  obtain ⟨g,rfl⟩ := quotientMap_surjective N B hC q
  rw [quotient_values]
  exact hInt inferInstance hp inferInstance X ell (OddDualityFiberGeometryR2.Ambient N B) action g

theorem quotient_coefficient_independent [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hInd : CoefficientIndependenceInput C) (ell' : CoefficientPrime p) :
    quotientVirtual C X ell N B hC action hdiag=
      quotientVirtual C X ell' N B hC action hdiag := by
  apply VirtualCharacter.character_injective
  funext q
  obtain ⟨g,rfl⟩ := quotientMap_surjective N B hC q
  rw [quotient_values,quotient_values]
  exact hInd inferInstance hp inferInstance X ell ell'
    (OddDualityFiberGeometryR2.Ambient N B) action g

theorem normal_signed_pairing (chi : Irr N) (beta : Irr (N ⊓ B : Subgroup A)) (z : ℤ)
    (hcontract : FiniteBimoduleContractionR8.contract
      (fun x => eulerTrace C X ell action (normalInclusion N B x)) (beta: _ → ℂ)=
      fun n => (z:ℂ)*chi n) :
    characterInnerProduct (fun n : normal N B => theta N B chi beta n)
      (fun n => VirtualCharacter.character (quotientVirtual C X ell N B hC action hdiag)
        (quotientMap N B hC n.val))=(z:ℂ) := by
  exact SkewLeviEulerVirtualR8.normal_signed_pairing N B hC (C.dimension X ell)
    (representation C X ell action) (C.lastDegree X ell)
    (degreewise_diagonal C X ell N B hC action hdiag) chi beta z hcontract
end Feit.SkewLeviCompactSupportR8
