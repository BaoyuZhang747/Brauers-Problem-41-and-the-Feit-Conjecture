import Feit.CyclotomicMatchedPairs
import Feit.SemilinearBasisMatrixReturnR13
import Feit.RepresentationHomBaseChangeR2
import Feit.CyclicComplexSemilinearReturnR20

/-! Fixed coordinates turn two actual semilinear laws with one quotient line
into the literal common-return matrices. The application to original Carter
data derives these laws from one response; this helper chooses neither a new
representation nor a new quotient character. -/
noncomputable section
namespace Feit.CyclotomicSemilinearCommonReturnR22
open RepresentationHomBaseChangeR2 SemilinearBasisMatrixReturnR13
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

section Coordinates
variable {G V : Type*} [Monoid G] [AddCommGroup V]
  [Module cyclotomicClosure V] [FiniteDimensional cyclotomicClosure V]

theorem coordinate_matrix (R : Representation cyclotomicClosure G V) (g : G) :
    cyclotomicRepresentationMatrix (coordinates R) g =
      matrixAlgEquiv (Module.finBasis cyclotomicClosure V).equivFun (R g) := rfl

theorem coordinates_character (R : Representation cyclotomicClosure G V) (g : G) :
    (coordinates R).character g = R.character g :=
  (congrFun (Representation.char_iso (coordinateEquiv R)) g).symm
end Coordinates

section Common
variable {Ω V W : Type*} [Group Ω] (N H : Subgroup Ω) [N.Normal]
  [AddCommGroup V] [Module cyclotomicClosure V] [FiniteDimensional cyclotomicClosure V]
  [AddCommGroup W] [Module cyclotomicClosure W] [FiniteDimensional cyclotomicClosure W]

def commonReturn (R : Representation cyclotomicClosure Ω V)
    (Xi : Representation cyclotomicClosure H W)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (nu : Ω ⧸ N →* cyclotomicClosureˣ)
    (T : V ≃ₛₗ[RingHomClass.toRingHom σ.toRingEquiv] V)
    (A : W ≃ₛₗ[RingHomClass.toRingHom σ.toRingEquiv] W)
    (hT : ∀ a x, T (R a x) = (nu (QuotientGroup.mk' N a) : cyclotomicClosure) • R a (T x))
    (hA : ∀ h x, A (Xi h x) =
      (nu (QuotientGroup.mk' N (h : Ω)) : cyclotomicClosure) • Xi h (A x)) :
    CyclotomicCommonReturn N H (coordinates R) (coordinates Xi) σ where
  returnCharacter := nu
  upperConjugator := returnMatrix (Module.finBasis cyclotomicClosure V).equivFun σ.toRingEquiv T
  lowerConjugator := returnMatrix (Module.finBasis cyclotomicClosure W).equivFun σ.toRingEquiv A
  upper_return a := by
    simpa only [coordinate_matrix, smul_mul_assoc, AlgEquiv.coe_ringEquiv] using
      returnMatrix_eq (Module.finBasis cyclotomicClosure V).equivFun σ.toRingEquiv T
        (R a) (nu (QuotientGroup.mk' N a) : cyclotomicClosure) (hT a)
  lower_return h := by
    simpa only [coordinate_matrix, smul_mul_assoc, AlgEquiv.coe_ringEquiv] using
      returnMatrix_eq (Module.finBasis cyclotomicClosure W).equivFun σ.toRingEquiv A
        (Xi h) (nu (QuotientGroup.mk' N (h : Ω)) : cyclotomicClosure) (hA h)
end Common

section BaseChange
variable {K Ω V W : Type*} [Field K] [Algebra K cyclotomicClosure]
  [Group Ω] (N H : Subgroup Ω) [N.Normal]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem baseChange_coordinates_character (R : Representation K Ω V) (a : Ω) :
    (coordinates (IntegralReduction.baseChange (k := cyclotomicClosure) R)).character a =
      algebraMap K cyclotomicClosure (R.character a) :=
  (coordinates_character _ a).trans (LinearMap.trace_baseChange _ cyclotomicClosure)

def mappedLine (nu : Ω ⧸ N →* Kˣ) : Ω ⧸ N →* cyclotomicClosureˣ :=
  (Units.map (algebraMap K cyclotomicClosure).toMonoidHom).comp nu

theorem mappedLine_apply (nu : Ω ⧸ N →* Kˣ) (q : Ω ⧸ N) :
    (mappedLine N nu q : cyclotomicClosure) = algebraMap K cyclotomicClosure (nu q : K) := rfl

/-- Scalar extension of the same upper/lower semilinear maps and quotient line.
The two representations in the result are fixed before gamma and sigma. -/
def baseChangeCommonReturn (R : Representation K Ω V) (Xi : Representation K H W)
    (gamma : K ≃+* K) (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hcompat : ∀ c : K, σ (algebraMap K cyclotomicClosure c) =
      algebraMap K cyclotomicClosure (gamma c))
    (nu : Ω ⧸ N →* Kˣ)
    (T : V ≃ₛₗ[RingHomClass.toRingHom gamma] V)
    (A : W ≃ₛₗ[RingHomClass.toRingHom gamma] W)
    (hT : ∀ a x, T (R a x) = (nu (QuotientGroup.mk' N a) : K) • R a (T x))
    (hA : ∀ h x, A (Xi h x) = (nu (QuotientGroup.mk' N (h : Ω)) : K) • Xi h (A x)) :
    CyclotomicCommonReturn N H
      (coordinates (IntegralReduction.baseChange (k := cyclotomicClosure) R))
      (coordinates (IntegralReduction.baseChange (k := cyclotomicClosure) Xi)) σ :=
  commonReturn N H _ _ σ (mappedLine N nu)
    (CyclicComplexSemilinearReturnR20.tensorEquiv gamma σ.toRingEquiv hcompat T)
    (CyclicComplexSemilinearReturnR20.tensorEquiv gamma σ.toRingEquiv hcompat A)
    (fun a x => CyclicComplexSemilinearReturnR20.tensor_return gamma σ.toRingEquiv hcompat
      R T (fun a => (nu (QuotientGroup.mk' N a) : K)) hT a x)
    (fun h x => CyclicComplexSemilinearReturnR20.tensor_return gamma σ.toRingEquiv hcompat
      Xi A (fun h => (nu (QuotientGroup.mk' N (h : Ω)) : K)) hA h x)

end BaseChange
end Feit.CyclotomicSemilinearCommonReturnR22
