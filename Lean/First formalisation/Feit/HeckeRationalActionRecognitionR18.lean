import Feit.HeckeScalarExtensionR18
import Feit.HeckeGeneratorSemilinearR16

/-! Identify the rational Hecke action inside a given coefficient-field
realization. The scalar-extension map and the realization are composed
literally; fixedness follows from the same specified generator operators. -/
noncomputable section
open scoped TensorProduct
namespace Feit.HeckeRationalActionRecognitionR18

variable (K : Type*) [Field K] [CharZero K]
  {G V I : Type*} [Group G] [AddCommGroup V] [Module K V]
  (M : CoxeterMatrix I) (q : I → ℚ) (ρ : Representation K G V)
  (Ψ : CoxeterHeckePresentationR2.Algebra K M
    (fun i => algebraMap ℚ K (q i)) ≃ₐ[K] Representation.IntertwiningMap ρ ρ)

def rationalEquiv :
    K ⊗[ℚ] CoxeterHeckePresentationR2.Algebra ℚ M q ≃ₐ[K]
      Representation.IntertwiningMap ρ ρ :=
  (HeckeScalarExtensionR18.scalarExtension ℚ K M q).trans Ψ

variable (T : I → Module.End K V)
  (hT : ∀ i, (Ψ (CoxeterHeckePresentationR2.generator K M
    (fun j => algebraMap ℚ K (q j)) i)).toLinearMap = T i)

include hT in
theorem rationalEquiv_generator (i : I) :
    (rationalEquiv K M q ρ Ψ
      (1 ⊗ₜ[ℚ] CoxeterHeckePresentationR2.generator ℚ M q i)).toLinearMap = T i := by
  change (Ψ (HeckeScalarExtensionR18.scalarExtension ℚ K M q
    (1 ⊗ₜ[ℚ] CoxeterHeckePresentationR2.generator ℚ M q i))).toLinearMap = T i
  rw [HeckeScalarExtensionR18.scalarExtension_generator]
  exact hT i

include hT in
theorem rationalAction_generator (i : I) :
    RationalHeckeSemilinearR2.rationalAction ρ (rationalEquiv K M q ρ Ψ)
      (CoxeterHeckePresentationR2.generator ℚ M q i) = T i :=
  rationalEquiv_generator K M q ρ Ψ T hT i

variable (γ : K ≃+* K)
local instance ringHomInvPairForward : RingHomInvPair γ.toRingHom γ.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv γ
local instance ringHomInvPairReverse : RingHomInvPair γ.symm.toRingHom γ.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm γ

include hT in
theorem fixes_rationalAction (S : V ≃ₛₗ[γ.toRingHom] V)
    (hfix : ∀ i x, S (T i x) = T i (S x)) :
    RationalHeckeSemilinearR2.FixesRationalAction ρ
      (rationalEquiv K M q ρ Ψ) γ S := by
  apply HeckeGeneratorSemilinearR16.fixesRationalAction_of_generators
    M q ρ (rationalEquiv K M q ρ Ψ) γ S
  intro i x
  simpa only [rationalAction_generator K M q ρ Ψ T hT] using hfix i x

end Feit.HeckeRationalActionRecognitionR18
