import Feit.CoxeterGalleryRegularGlobalR30
import Feit.F4CoxeterCoefficientRowsR30

/-! The original rational-cuspidal all-place attachment at K=Q(zeta8).
The local premise is an internal proved join, not a published source input.
One local character precedes all local automorphisms; its embedding agrees
on the entire prescribed finite coefficient field. -/
noncomputable section
namespace Feit.F4RationalCuspidalGlobalR31
namespace Internal
open NumberField IsDedekindDomain EndomorphismFixedPeriodR11
open CyclicAutomorphismAmbient CoxeterGalleryRegularGlobalR30
open F4CoxeterCoefficientRowsR30

variable {X : Type*} [Group X] {sigma : X →* X} {f : ℕ} {hr : 0 < 2 * f}
  [Finite (fixed sigma (2 * f))]
local notation "S" => fixed sigma (2 * f)
local notation "phi" => automorphism sigma (2 * f) hr
variable (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
  (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K)

variable (alpha : cyclotomicClosureˣ)
local notation "D" => finiteAmbient K hK hI (sigma := sigma) (hr := hr) alpha
local notation "E" => coefficientField K hK hI (sigma := sigma) (hr := hr) alpha
local notation "Base" => baseField K hK hI (sigma := sigma) (hr := hr) alpha
local notation "Places" => HeightOneSpectrum (𝓞 Base)

def Models :=
  ∀ v : CoxeterGalleryRegularGlobalR30.Places K hK hI (sigma := sigma) (hr := hr) alpha,
    CyclotomicLocalKummer.LocalModel
      (baseField K hK hI (sigma := sigma) (hr := hr) alpha)
      (coefficientField K hK hI (sigma := sigma) (hr := hr) alpha) v

variable (chi : Irr (fixed sigma (2 * f)))
  (models : Models K hK hI (sigma := sigma) (hr := hr) alpha)
  (hA : BrauerRealisationInput (Ambient (automorphism sigma (2 * f) hr)))

local instance completionCharZero (v : Places) : CharZero (v.adicCompletion Base) :=
  charZero_of_injective_ringHom (algebraMap Base (v.adicCompletion Base)).injective

local instance closureCharZero (v : Places) : CharZero (models v).closure :=
  charZero_of_injective_ringHom (models v).coefficientEmbedding.injective

/-- This premise is supplied by the actual two-part/odd-part joining proof. -/
def JoinedLocalReturns : Prop :=
  ∀ (v : Places) (hv : ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}))
    (j : cyclotomicClosure →ₐ[ℚ] (models v).closure),
    (∀ x : E, j (IntermediateField.inclusion (D).toAmbient.field_le_closure x) =
      (models v).coefficientEmbedding x) →
    ∃ Y : CharacterExtensions (normal phi) (normalCharacter phi chi),
    ∃ ell : ((models v).closure ≃ₐ[v.adicCompletion Base] (models v).closure) →
      Ambient phi ⧸ normal phi →* cyclotomicClosureˣ,
      (∀ tau, ell tau (generator phi) = CyclotomicKummerCocycle.ratio alpha
        (LocalCyclotomicRestrictionR29.localRestriction j tau)) ∧
      ∀ tau,
        Irr.galoisConjugate hA (LocalCyclotomicRestrictionR29.localRestriction j tau) Y.val =
          Y.val.twist ((CuspidalSignedVirtualBridgeR29.complexLine (ell tau)).comp
            (QuotientGroup.mk' (normal phi)))

/-- Both rational positive rows use alpha=1; the negative row uses the SAME
alpha with alpha^(2*f)=-1. All places away from2, including3, are retained. -/
theorem exists_original_returns
    (horder : orderOf phi = 2 * f) (hchi : chi.field = ⊥)
    (hinv : ∀ g : S, chi (phi g) = chi g)
    (hpower : ((alpha : cyclotomicClosure) : ℂ) ^ (2 * f) = 1 ∨
      ((alpha : cyclotomicClosure) : ℂ) ^ (2 * f) = -1)
    (hjoined : JoinedLocalReturns K hK hI (sigma := sigma) (hr := hr) alpha chi models hA) :
    ∃ Z : Irr (Ambient phi),
      (∀ g : S, Z (SemidirectProduct.inl g) = chi g) ∧
      ∀ tau : (IntermediateField.restrict hK).fixingSubgroup,
        ∃ ell : Ambient phi ⧸ normal phi →* ℂˣ,
          Irr.galoisConjugate hA tau.val Z =
            Z.twist (ell.comp (QuotientGroup.mk' (normal phi))) ∧
          (ell (generator phi) : ℂ) =
            ((tau.val (alpha : cyclotomicClosure) / alpha : cyclotomicClosure) : ℂ) := by
  classical
  have hfield : chi.field ≤ K := by rw [hchi]; exact bot_le
  have hmem : ((alpha : cyclotomicClosure) ^ orderOf phi : ℂ) ∈ K := by
    rw [horder]
    change (((alpha : cyclotomicClosure) : ℂ) ^ (2 * f)) ∈ K
    rcases hpower with hp | hp
    · rw [hp]; exact K.one_mem
    · rw [hp]; exact K.neg_mem K.one_mem
  let excluded := (places_above_two_finite Base).toFinset
  apply LocalGlobalSemidirectTheorem.exists_returns phi chi K hK hfield alpha hmem
    (sourceFieldCase K hI (orderOf phi)) hA hinv excluded models
  · intro v hv
    have hv2 : ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) := by
      intro h
      exact hv ((places_above_two_finite Base).mem_toFinset.mpr h)
    obtain ⟨j, hj⟩ := G2CoxeterLocalModelR29.exists_coefficient_embedding E Base
      (models v) (D).toAmbient.field_le_closure
    obtain ⟨Y, ell, hell, hreturn⟩ := hjoined v hv2 j hj
    exact G2CoxeterLocalModelR29.localReturns_of_return E Base (models v)
      (D).toAmbient.field_le_closure j hj (normal phi) (normalCharacter phi chi)
      (D).toAmbient.character_field_le (generator phi) (generator_spans phi) alpha
      (D).parameter_mem hA Y ell hell hreturn
  · exact Or.inl (Or.inr hI)

end Internal

open NumberField IsDedekindDomain EndomorphismFixedPeriodR11
open CyclicAutomorphismAmbient F4CoxeterCoefficientRowsR30

variable {X : Type*} [Group X] {sigma : X →* X} {f : ℕ} {hr : 0 < 2 * f}
  [Finite (fixed sigma (2 * f))] (alpha : cyclotomicClosureˣ)

/-- The original coefficient models, definitionally the prescribed K8/E models. -/
abbrev Models := Internal.Models (cyclotomicField 8)
  (cyclotomicField_le_closure (by decide : 0 < 8)) eighth_I_mem
  (sigma := sigma) (hr := hr) alpha

/-- The same internal local-joining premise on the entire prescribed E. -/
abbrev JoinedLocalReturns (chi : Irr (fixed sigma (2 * f)))
    (models : Models (sigma := sigma) (hr := hr) alpha)
    (hA : BrauerRealisationInput (Ambient (automorphism sigma (2 * f) hr))) : Prop :=
  Internal.JoinedLocalReturns (cyclotomicField 8)
    (cyclotomicField_le_closure (by decide : 0 < 8)) eighth_I_mem
    (sigma := sigma) (hr := hr) alpha chi models hA

/-- The original K8 conclusion, by specialization of the identical field argument. -/
theorem exists_original_returns (chi : Irr (fixed sigma (2 * f)))
    (models : Models (sigma := sigma) (hr := hr) alpha)
    (hA : BrauerRealisationInput (Ambient (automorphism sigma (2 * f) hr)))
    (horder : orderOf (automorphism sigma (2 * f) hr) = 2 * f)
    (hchi : chi.field = ⊥)
    (hinv : ∀ g : fixed sigma (2 * f), chi (automorphism sigma (2 * f) hr g) = chi g)
    (hpower : ((alpha : cyclotomicClosure) : ℂ) ^ (2 * f) = 1 ∨
      ((alpha : cyclotomicClosure) : ℂ) ^ (2 * f) = -1)
    (hjoined : JoinedLocalReturns (sigma := sigma) (hr := hr) alpha chi models hA) :
    ∃ Z : Irr (Ambient (automorphism sigma (2 * f) hr)),
      (∀ g : fixed sigma (2 * f), Z (SemidirectProduct.inl g) = chi g) ∧
      ∀ tau : (IntermediateField.restrict
          (cyclotomicField_le_closure (by decide : 0 < 8))).fixingSubgroup,
        ∃ ell : Ambient (automorphism sigma (2 * f) hr) ⧸
            normal (automorphism sigma (2 * f) hr) →* ℂˣ,
          Irr.galoisConjugate hA tau.val Z =
            Z.twist (ell.comp (QuotientGroup.mk' (normal (automorphism sigma (2 * f) hr)))) ∧
          (ell (generator (automorphism sigma (2 * f) hr)) : ℂ) =
            ((tau.val (alpha : cyclotomicClosure) / alpha : cyclotomicClosure) : ℂ) :=
  Internal.exists_original_returns (cyclotomicField 8)
    (cyclotomicField_le_closure (by decide : 0 < 8)) eighth_I_mem
    (sigma := sigma) (hr := hr) alpha chi models hA horder hchi hinv hpower hjoined

end Feit.F4RationalCuspidalGlobalR31
