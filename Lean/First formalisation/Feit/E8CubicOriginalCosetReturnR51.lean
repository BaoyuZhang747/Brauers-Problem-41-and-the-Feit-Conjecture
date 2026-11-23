import Feit.CyclicNormExtensionReturns
import Feit.CubicCosetResidueR12

/-! The cubic argument's coset scalar is the coefficient return of the SAME
prescribed extension. Its root-of-unity bound and scalar twist on every
point of the original coset are derived. The retained integral residue and
coset norm theorem then forces an actual normal-centralizer divisor.
No Shintani correspondence, conductor, or normalized cubic phase is assumed
constructed here; their original source application remains separate. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicOriginalCosetReturnR51

open CyclicNormExtensionReturns CosetConjugacyAverageR12

variable {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
  (theta : Irr N) (X : CharacterExtensions N theta)
  (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure)
  (htheta : theta.field ≤ K) (hA : BrauerRealisationInput A)

local instance quotientCardNeZero : NeZero (Nat.card (A ⧸ N)) :=
  ⟨(Nat.card_pos (α := A ⧸ N)).ne'⟩

/-- The actual return evaluated at the original coset generator. -/
def returnRoot
    (sigma : (IntermediateField.restrict hK).fixingSubgroup) (g : A) :
    rootsOfUnity (Nat.card (A ⧸ N)) cyclotomicClosure :=
  ⟨LinearCharacterGalois.closure (returnLine N theta X K hK htheta hA sigma)
      (QuotientGroup.mk' N g), by
    apply (mem_rootsOfUnity' _ _).mpr
    have h := congrArg Units.val (show
        LinearCharacterGalois.closure (returnLine N theta X K hK htheta hA sigma)
          (QuotientGroup.mk' N g) ^ Nat.card (A ⧸ N) = 1 by
      rw [← map_pow, pow_card_eq_one', map_one])
    exact h⟩

/-- The scalar equality holds even where the character value vanishes. -/
theorem original_coset_scalar
    (sigma : (IntermediateField.restrict hK).fixingSubgroup)
    (g : A) (x : Coset N g) :
    sigma.val (X.val.closureValue x.val) =
      ((returnRoot N theta X K hK htheta hA sigma g : cyclotomicClosureˣ) :
        cyclotomicClosure) * X.val.closureValue x.val := by
  have hq : QuotientGroup.mk' N x.val = QuotientGroup.mk' N g := by
    apply QuotientGroup.eq_iff_div_mem.mpr
    simpa only [div_eq_mul_inv] using x.property
  have he := congrArg (fun Y : CharacterExtensions N theta => Y x.val)
    (returnLine_smul N theta X K hK htheta hA sigma)
  have hpoint := (CharacterExtensions.smul_apply N theta
    (returnLine N theta X K hK htheta hA sigma) X x.val).symm.trans
      (he.trans (CharacterExtensions.galois_apply N theta hA sigma.val
        (ExtensionGaloisCocycleAction.fixes_theta N theta K hK htheta sigma) X x.val))
  have h : (returnLine N theta X K hK htheta hA sigma
      (QuotientGroup.mk' N g) : ℂ) * X x.val =
      (sigma.val (X.val.closureValue x.val) : ℂ) :=
    (congrArg (fun q => (returnLine N theta X K hK htheta hA sigma q : ℂ) * X x.val)
      hq.symm).trans hpoint
  apply Subtype.ext
  change (sigma.val (X.val.closureValue x.val) : ℂ) =
    ((LinearCharacterGalois.closure
      (returnLine N theta X K hK htheta hA sigma)
        (QuotientGroup.mk' N g) : cyclotomicClosure) : ℂ) *
      (X.val.closureValue x.val : ℂ)
  rw [LinearCharacterGalois.closure_coe, Irr.closureValue_coe]
  exact h.symm

/-- A nontrivial prime-to-p part of the actual return forces a divisor of
an actual N-centralizer in the SAME original coset. -/
theorem original_nontrivial_return_forces_centralizer
    (sigma : (IntermediateField.restrict hK).fixingSubgroup)
    (g : A) (p : ℕ) (hp : p.Prime)
    (hfix : ∀ n : ℕ, p.Coprime n → ∀ z : cyclotomicClosure,
      z ^ n = 1 → sigma.val z = z)
    (hregular : primeRegularPart hp
      (returnRoot N theta X K hK htheta hA sigma g) ≠ 1) :
    ∃ x : A, x * g⁻¹ ∈ N ∧ p ∣ Nat.card (centralizer N x) := by
  apply CubicCosetResidueR12.exists_centralizer_dvd N X.val
    ⟨theta, X.property⟩ g p hp sigma.val hfix (Nat.card (A ⧸ N))
    (returnRoot N theta X K hK htheta hA sigma g) hregular
  intro x
  have hv : characterInField (X.val : A → ℂ)
      (CubicCosetResidueR12.valueFieldBound X.val) x.val =
      X.val.closureValue x.val := by
    apply Subtype.ext
    exact (Irr.closureValue_coe X.val x.val).symm
  rw [hv]
  exact original_coset_scalar N theta X K hK htheta hA sigma g x

/-- Excluding p from all original coset centralizers removes the prime-to-p
part of the SAME return; no selected character or cochain is replaced. -/
theorem original_return_primary_of_centralizers
    (sigma : (IntermediateField.restrict hK).fixingSubgroup)
    (g : A) (p : ℕ) (hp : p.Prime)
    (hfix : ∀ n : ℕ, p.Coprime n → ∀ z : cyclotomicClosure,
      z ^ n = 1 → sigma.val z = z)
    (hcentralizers : ∀ x : A, x * g⁻¹ ∈ N →
      ¬p ∣ Nat.card (centralizer N x)) :
    primeRegularPart hp (returnRoot N theta X K hK htheta hA sigma g) = 1 := by
  by_contra h
  obtain ⟨x, hx, hd⟩ := original_nontrivial_return_forces_centralizer
    N theta X K hK htheta hA sigma g p hp hfix h
  exact hcentralizers x hx hd

end Feit.E8CubicOriginalCosetReturnR51
