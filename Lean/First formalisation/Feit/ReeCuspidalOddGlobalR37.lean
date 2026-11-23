import Feit.CuspidalWholeCarrierLocalR33
import Feit.OrdinaryFieldLocalGlobalUpperR32
import Feit.G2CoxeterOriginalGlobalUpperR29

/-! The odd-period local/global connection for the two cubic Ree characters.
The signed local family and the same phase are retained. This connection uses
the odd alternative of the existing theorem and does not require I in K. -/
noncomputable section
namespace Feit.ReeCuspidalOddGlobalR37
set_option Elab.async false
open NumberField IsDedekindDomain CyclicAutomorphismAmbient
open LocalCyclotomicRestrictionR29 (localRestriction)
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier lowerNormal)

attribute [local instance] G2CoxeterLocalModelR29.completionCharZero
  G2CoxeterLocalModelR29.closureCharZero

variable {S : Type*} [Group S] [Fintype S] (phi : MulAut S)
  (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
  (hK : K ≤ cyclotomicClosure) (hodd : Odd (orderOf phi))

def fieldCase : LocalGlobalSourceAmbient.FieldCase (orderOf phi) K := Or.inl hodd

def finiteAmbient (alpha : cyclotomicClosureˣ) :=
  LocalGlobalSourceAmbient.ambient (Ambient phi) K hK (alpha : cyclotomicClosure)
    (Nat.card (Ambient phi ⧸ normal phi)) Nat.card_pos
    (LocalGlobalSemidirectTheorem.quotientFieldCase phi K (fieldCase phi K hodd))

abbrev coefficientField (alpha : cyclotomicClosureˣ) : IntermediateField ℚ ℂ :=
  (finiteAmbient phi K hK hodd alpha).toAmbient.field

abbrev baseField (alpha : cyclotomicClosureˣ) :
    IntermediateField ℚ (coefficientField phi K hK hodd alpha) :=
  IntermediateField.restrict (finiteAmbient phi K hK hodd alpha).base_le

abbrev Places (alpha : cyclotomicClosureˣ) :=
  HeightOneSpectrum (𝓞 (baseField phi K hK hodd alpha))

def Models (alpha : cyclotomicClosureˣ) :=
  ∀ v : Places phi K hK hodd alpha,
    CyclotomicLocalKummer.LocalModel (baseField phi K hK hodd alpha)
      (coefficientField phi K hK hodd alpha) v

def localBaseEmbedding (alpha : cyclotomicClosureˣ)
    (v : Places phi K hK hodd alpha) :
    K →ₐ[ℚ] v.adicCompletion (baseField phi K hK hodd alpha) :=
  ((algebraMap (baseField phi K hK hodd alpha)
    (v.adicCompletion (baseField phi K hK hodd alpha))).toRatAlgHom).comp
      (IntermediateField.restrictAlgEquiv
        (finiteAmbient phi K hK hodd alpha).base_le).toAlgHom

variable (alpha : cyclotomicClosureˣ) (chi : Irr S)
  (hchiK : chi.field ≤ K) (hinv : ∀ s, chi (phi s) = chi s)
  (r : ℕ) (horder : orderOf phi = r) (p : ℕ) (hp : p.Prime)
  (b xi q0 : Kˣ) (a : ℤ) (hb : b = xi * q0 ^ a)
  (hq : (q0 : K) = (p : K) ^ r)
  (halpha : (((alpha : cyclotomicClosure) : ℂ) ^ r) = ((xi : K) : ℂ))
  (models : Models phi K hK hodd alpha)
  (hA : BrauerRealisationInput (Ambient phi))

local notation "FA" => finiteAmbient phi K hK hodd alpha
local notation "E" => coefficientField phi K hK hodd alpha
local notation "Base" => baseField phi K hK hodd alpha
local notation "iK" => localBaseEmbedding phi K hK hodd alpha
local notation "HL" => carrier phi (⊤ : Subgroup S) 1
local notation "NL" => Subgroup.subgroupOf (lower phi (⊤ : Subgroup S)) (HL)

include hchiK hinv horder hp hb hq halpha in
theorem exists_returns
    (hHL : BrauerRealisationInput (HL)) (hNL : BrauerRealisationInput (NL))
    (hQL : letI := (CyclicLiftQuotientR14.lowerNormal phi (⊤ : Subgroup S) 1
      (CuspidalWholeCarrierLocalR33.top_stable phi) (Subgroup.one_mem _))
      BrauerRealisationInput ((HL) ⧸ (NL)))
    (D : ∀ v : Places phi K hK hodd alpha,
      ¬v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) →
      CuspidalSignedFrobeniusFamilyR29.Data (v.adicCompletion Base) S phi r
        (Units.map (iK v).toMonoidHom b) (Units.map (iK v).toMonoidHom q0)
        (CuspidalWholeCarrierLocalR33.localValues K (iK v) chi hchiK))
    (hcompare : ∀ (v : Places phi K hK hodd alpha),
      ¬v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) →
      ∀ (j : cyclotomicClosure →ₐ[ℚ] (models v).closure),
      (∀ x : E, j (IntermediateField.inclusion (FA).toAmbient.field_le_closure x) =
        (models v).coefficientEmbedding x) →
      CyclotomicVirtualTraceComparisonInputR29.Input (HL) (models v).closure j) :
    ∃ Z : Irr (Ambient phi), (∀ s, Z (SemidirectProduct.inl s) = chi s) ∧
      ∀ tau : (IntermediateField.restrict hK).fixingSubgroup,
        ∃ ell : Ambient phi ⧸ normal phi →* ℂˣ,
          Irr.galoisConjugate hA tau.val Z =
            Z.twist (ell.comp (QuotientGroup.mk' (normal phi))) ∧
          (ell (generator phi) : ℂ) =
            ((tau.val (alpha : cyclotomicClosure) / alpha : cyclotomicClosure) : ℂ) := by
  classical
  have hpower : (((alpha : cyclotomicClosure) : ℂ) ^ r) ∈ K := by
    rw [halpha]
    exact (xi : K).property
  have hmem : ((alpha : cyclotomicClosure) ^ orderOf phi : ℂ) ∈ K := by
    simpa only [horder, IntermediateField.coe_pow] using hpower
  let excluded := (OrdinaryFieldLocalGlobalUpperR32.places_above_prime_finite Base p hp).toFinset
  apply LocalGlobalSemidirectTheorem.exists_returns phi chi K hK hchiK alpha hmem
    (fieldCase phi K hodd) hA hinv excluded models
  · intro v hv
    change Places phi K hK hodd alpha at v
    have hvp : ¬v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
      intro h
      exact hv ((OrdinaryFieldLocalGlobalUpperR32.places_above_prime_finite Base p hp).mem_toFinset.mpr h)
    obtain ⟨j, hj⟩ := G2CoxeterLocalModelR29.exists_coefficient_embedding E Base
      (models v) (FA).toAmbient.field_le_closure
    apply OrdinaryFieldLocalGlobalUpperR32.local_returns_of_hc phi chi E Base
      (models v) (FA).toAmbient.field_le_closure j hj
      (FA).toAmbient.character_field_le alpha (FA).parameter_mem hA
    have hcompat : ∀ (z : cyclotomicClosure) (hz : (z : ℂ) ∈ K),
        j z = algebraMap (v.adicCompletion Base) (models v).closure
          (iK v ⟨z, hz⟩) := by
      intro z hz
      exact G2CoxeterOriginalGlobalUpperR29.restricted_base_compatibility
        E K (FA).base_le (FA).toAmbient.field_le_closure (models v) j hj ⟨z, hz⟩
    have hblocal : Units.map (iK v).toMonoidHom b =
        Units.map (iK v).toMonoidHom xi * (Units.map (iK v).toMonoidHom q0) ^ a := by
      simpa only [map_mul, map_zpow] using congrArg (Units.map (iK v).toMonoidHom) hb
    have hqlocal : ((Units.map (iK v).toMonoidHom q0 : (v.adicCompletion Base)ˣ) :
        v.adicCompletion Base) = (p : v.adicCompletion Base) ^ r := by
      change iK v (q0 : K) = _
      rw [hq, map_pow, map_natCast]
    have hplocal : (p : v.adicCompletion Base) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hroot : j (alpha : cyclotomicClosure) ^ r =
        algebraMap (v.adicCompletion Base) (models v).closure
          ((Units.map (iK v).toMonoidHom xi : (v.adicCompletion Base)ˣ) :
            v.adicCompletion Base) := by
      rw [← map_pow]
      have he : (alpha : cyclotomicClosure) ^ r =
          ⟨((xi : K) : ℂ), hK (xi : K).property⟩ := by
        apply Subtype.ext
        exact halpha
      rw [he]
      exact hcompat _ (xi : K).property
    obtain ⟨Z, hZ, hreturn⟩ := CuspidalWholeCarrierLocalR33.exists_local phi K (iK v) j
      hcompat chi hchiK r horder (Units.map (iK v).toMonoidHom b)
      (Units.map (iK v).toMonoidHom xi) (Units.map (iK v).toMonoidHom q0)
      a hblocal (p : v.adicCompletion Base) hplocal hqlocal (D v hvp) alpha hroot hpower
      hA hHL hNL hQL (hcompare v hvp j hj)
    refine ⟨alpha, rfl, Z, hZ, ?_⟩
    intro tau
    obtain ⟨ell, hext, hell⟩ := hreturn tau
    let line := ell.comp (quotientEquiv phi).symm.toMonoidHom
    have hcomp : line.comp (SemidirectProduct.rightHom :
        Ambient phi →* Subgroup.zpowers phi) = ell.comp (QuotientGroup.mk' (normal phi)) := by
      apply MonoidHom.ext
      intro x
      change ell ((quotientEquiv phi).symm x.right) = ell (QuotientGroup.mk' (normal phi) x)
      rw [← quotientEquiv_mk phi x, MulEquiv.symm_apply_apply]
    have hgen : line (generatorAut phi) = ell (generator phi) := by
      change ell ((quotientEquiv phi).symm (generatorAut phi)) = _
      rw [← quotientEquiv_generator phi, MulEquiv.symm_apply_apply]
    refine ⟨line, ?_, ?_⟩
    · rw [hcomp]
      exact hext
    · have he : (LinearCharacterGalois.closure line (generatorAut phi) : cyclotomicClosure) =
          localRestriction j tau (alpha : cyclotomicClosure) / alpha := by
        apply Subtype.ext
        rw [LinearCharacterGalois.closure_coe, hgen]
        exact hell
      rw [he, LocalCyclotomicRestrictionR29.localRestriction_ratio]
  · exact Or.inl (Or.inl hodd)
end Feit.ReeCuspidalOddGlobalR37
