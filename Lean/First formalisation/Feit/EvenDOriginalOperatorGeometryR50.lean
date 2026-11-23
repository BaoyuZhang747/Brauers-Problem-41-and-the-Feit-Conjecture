import Feit.EvenDOriginalNormalOperatorsR50
import Feit.EvenDOriginalVirtualMatchedR44
import Feit.SignedGaloisOperatorFieldR7

/-! Primitive normal geometry and universal ordinary-series operators on the
SAME original M. The data is fixed before chi and beta are selected. The
retained varying skew-word comparison and normal-only radical independence
construct the selected Source on the literal original normal coordinates.
Constant and varying varieties remain distinct; actual original radical,
point, Frobenius and scheme applications are not inferred from this adapter. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalOperatorGeometryR50
open EvenDOriginalAmbientFibreR44 EvenDOriginalVirtualMatchedR44
open ClassicalCompactSupportInterfaceR8

variable {S B : Type} [Group S] [Finite S] [Group B] [Finite B]
  (a : B →* MulAut S) (M : Subgroup S) (b : B →* MulAut M)
  (hab : ∀ z m, (b z m : S)=a z m)

local instance ambientFinite : Finite (A a) :=
  Finite.of_equiv (S × B) SemidirectProduct.equivProd.symm

/-- Original normal-product geometry and its universal DL definitions.
No selected chi, beta, signed contraction or Source is a field. -/
structure Input
    (series : Set (Irr M))
    (R : (M → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure)) where
  raw : EvenDOriginalOrdinaryPreimageR48.RawSource
    (normal a) (lower a M b hab) ⊤
  varying : TrialityOriginalSkewSourceR50.SkewData raw.k
    (normal a) ((normal a).subgroupOf (lower a M b hab))
  support : SupportInput raw.C
  iso : IsomorphismTransportInput raw.C
  ordinary : ∀ beta ∈ series,
    FiniteBimoduleContractionR8.contract
      (eulerTrace raw.C
        (EvenDOriginalNormalOperatorsR50.varyingComparison
          (normal a) (lower a M b hab) ⊤ raw varying).target raw.ell
        (EvenDOriginalNormalOperatorsR50.varyingComparison
          (normal a) (lower a M b hab) ⊤ raw varying).targetAction)
      (lowerCharacter a M b hab beta : _ → ℂ)=
        fun n => (R beta.closureValue ((normalEquiv a).symm n) : ℂ)
  radical : ∀ beta ∈ series, ∃ shift : ℕ,
    FiniteBimoduleContractionR8.contract raw.normalTrace
      (lowerCharacter a M b hab beta : _ → ℂ)=
        fun n => (-1 : ℂ)^shift * FiniteBimoduleContractionR8.contract
          (eulerTrace raw.C
            (EvenDOriginalNormalOperatorsR50.varyingComparison
              (normal a) (lower a M b hab) ⊤ raw varying).source raw.ell
            (EvenDOriginalNormalOperatorsR50.varyingComparison
              (normal a) (lower a M b hab) ⊤ raw varying).sourceAction)
          (lowerCharacter a M b hab beta : _ → ℂ) n

/-- The internally selected beta is transported through the existing literal
normal/lower equivalences. The sign is derived from the same original R. -/
theorem source_for_selected
    (series : Set (Irr M))
    (R : (M → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))
    (D : Input a M b hab series R)
    (chi : Irr S) (beta : Irr M) (hbeta : beta ∈ series) (sign : ℕ)
    (hsigned : ∀ n, chi n=((-1 : cyclotomicClosure)^sign *
      R beta.closureValue n : ℂ)) :
    Nonempty (EvenDOriginalPreimageSourceR48.Source
      (normal a) (lower a M b hab) ⊤ (upper a chi)
      (lowerCharacter a M b hab beta)) := by
  refine EvenDOriginalNormalOperatorsR50.source_of_original_normal_operators
    (normal a) (lower a M b hab) ⊤ D.raw D.varying D.support D.iso
    {lowerCharacter a M b hab beta}
    (fun _ n => (R beta.closureValue ((normalEquiv a).symm n) : ℂ))
    ?_ ?_ (upper a chi) (lowerCharacter a M b hab beta)
    (Set.mem_singleton _) sign ?_
  · intro theta htheta
    obtain rfl := Set.mem_singleton_iff.mp htheta
    exact D.ordinary beta hbeta
  · intro theta htheta
    obtain rfl := Set.mem_singleton_iff.mp htheta
    exact D.radical beta hbeta
  · funext n
    have hsign : (-1 : cyclotomicClosure)^sign *
        (-1 : cyclotomicClosure)^sign=1 := by
      rw [← mul_pow]
      simp
    have he : R beta.closureValue ((normalEquiv a).symm n)=
        (-1 : cyclotomicClosure)^sign * chi.closureValue ((normalEquiv a).symm n) := by
      rw [SignedGaloisOperatorFieldR7.closure_equality R chi beta sign hsigned,
        ← mul_assoc, hsign, one_mul]
    have heC : (R beta.closureValue ((normalEquiv a).symm n) : ℂ)=
        (-1 : ℂ)^sign * chi ((normalEquiv a).symm n) := by
      simpa using congrArg (fun z : cyclotomicClosure => (z : ℂ)) he
    simpa only [upper, VirtualFiberProduct.pullbackIrr_apply] using heC

set_option pp.maxSteps 20000 in
#check Input
set_option pp.maxSteps 20000 in
#check Input.mk
set_option pp.maxSteps 20000 in
#check source_for_selected
end Feit.EvenDOriginalOperatorGeometryR50
