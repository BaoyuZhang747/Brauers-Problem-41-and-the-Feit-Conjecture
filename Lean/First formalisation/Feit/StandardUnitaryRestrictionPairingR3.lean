import Feit.FiniteInductionPairingR3
import Feit.StandardUnitaryInductionR3
import Feit.CenteredStandardSpecialUnitaryR3

/-! Exact reciprocity from the common identity-Gram GU induced family to the
original standard-SU selector subgroup. The constructed signed Hermitian
isometry is the same on both sides. The ambient representation may be reducible;
an irreducible chi is substituted only by a literal restriction equality.
No GGGR label, rationality or multiplicity conclusion is assumed. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.StandardUnitaryRestrictionPairingR3
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
    (n : ℕ) (hsize : ∑ s, lengths s = n)

local instance : Finite (standardSU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

/-- The literal determinant-one inclusion, followed by the specified size reindexing. -/
def specialInclusion : standardSU F K hquad (∑ s, lengths s) →* standardGU F K hquad n :=
  (HermitianIsometryGroupEquivR3.standardReindexEquiv (finCongr hsize)
    (QuadraticFiniteFieldTraceOneR2.sigma F K hquad).toRingEquiv).toMonoidHom.comp
      (toGU F K hquad _)

theorem specialInclusion_upper (u : CenteredUnitaryThetaRadicalR3.upper F K hquad lengths) :
    specialInclusion F K hquad lengths n hsize (upperInclusion F K hquad lengths u) =
      StandardUnitaryInductionR3.inclusion F K hquad lengths n hsize u := by
  change HermitianIsometryGroupEquivR3.standardReindexEquiv (finCongr hsize)
      (QuadraticFiniteFieldTraceOneR2.sigma F K hquad).toRingEquiv
      (toGU F K hquad _ (upperInclusion F K hquad lengths u)) =
    HermitianIsometryGroupEquivR3.standardReindexEquiv (finCongr hsize)
      (QuadraticFiniteFieldTraceOneR2.sigma F K hquad).toRingEquiv
      (standardUnitaryEquiv F K hquad lengths
        (UnitaryStaircaseInductionR3.guInclusion F K hquad lengths u))
  rw [upperInclusion_toGU]

omit [DecidableEq S] in
@[simp] theorem specialInclusion_same_size (g : standardSU F K hquad (∑ s, lengths s)) :
    specialInclusion F K hquad lengths (∑ s, lengths s) rfl g = toGU F K hquad _ g := by
  apply Subtype.ext
  apply Units.ext
  ext i j
  rfl

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

theorem restriction_pairing (ρ : Representation ℂ (standardGU F K hquad n) W) :
    characterInnerProduct (StandardUnitaryInductionR3.induced F K hquad lengths n hsize p)
        ρ.character =
      characterInnerProduct (upperEta F K hquad lengths p)
        (fun u => Representation.character
          (ρ.comp (specialInclusion F K hquad lengths n hsize)) u.val) := by
  rw [StandardUnitaryInductionR3.induced, FiniteInductionPairingR3.induced_irr]
  have h₁ := VirtualFiberProduct.pairing_comp_equiv
    (StandardUnitaryInductionR3.upperEquiv F K hquad lengths n hsize)
    (StandardUnitaryInductionR3.inducingEta F K hquad lengths n hsize p)
    (fun u => ρ.character u.val)
  have h₂ := VirtualFiberProduct.pairing_comp_equiv
    (CenteredStandardSpecialUnitaryR3.upperEquiv F K hquad lengths)
    (upperEta F K hquad lengths p)
    (fun u => Representation.character
      (ρ.comp (specialInclusion F K hquad lengths n hsize)) u.val)
  rw [← h₁, ← h₂]
  congr 1
  funext u
  rw [StandardUnitaryInductionR3.inducingEta_original, upperEta_original]

theorem restriction_pairing_irr (ρ : Irr (standardGU F K hquad n))
    (χ : Irr (standardSU F K hquad (∑ s, lengths s)))
    (hχ : ∀ g, χ g = ρ (specialInclusion F K hquad lengths n hsize g)) :
    characterInnerProduct (StandardUnitaryInductionR3.induced F K hquad lengths n hsize p) ρ =
      characterInnerProduct (upperEta F K hquad lengths p)
        ((χ : standardSU F K hquad (∑ s, lengths s) → ℂ) ∘
          (CenteredStandardSpecialUnitaryR3.upperImage F K hquad lengths).subtype) := by
  have h := restriction_pairing F K hquad lengths n hsize p ρ.realization.representation
  have hρ : ρ.realization.representation.character = (ρ : _ → ℂ) := ρ.realization_character
  have hc (g : standardSU F K hquad (∑ s, lengths s)) :
      Representation.character (ρ.realization.representation.comp
        (specialInclusion F K hquad lengths n hsize)) g =
          ρ (specialInclusion F K hquad lengths n hsize g) :=
    congrFun ρ.realization_character (specialInclusion F K hquad lengths n hsize g)
  rw [hρ] at h
  rw [h]
  congr 1
  funext u
  exact (hc u.val).trans (hχ u.val).symm

/-- At the original total dimension the restriction map is exactly standard SU → GU. -/
theorem same_size_pairing_irr (ρ : Irr (standardGU F K hquad (∑ s, lengths s)))
    (χ : Irr (standardSU F K hquad (∑ s, lengths s)))
    (hχ : ∀ g, χ g = ρ (toGU F K hquad _ g)) :
    characterInnerProduct
        (StandardUnitaryInductionR3.induced F K hquad lengths (∑ s, lengths s) rfl p) ρ =
      characterInnerProduct (upperEta F K hquad lengths p)
        ((χ : standardSU F K hquad (∑ s, lengths s) → ℂ) ∘
          (CenteredStandardSpecialUnitaryR3.upperImage F K hquad lengths).subtype) :=
  restriction_pairing_irr F K hquad lengths _ rfl p ρ χ
    (fun g => by simpa only [specialInclusion_same_size] using hχ g)

end Feit.StandardUnitaryRestrictionPairingR3
