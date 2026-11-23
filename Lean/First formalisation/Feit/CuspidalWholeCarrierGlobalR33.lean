import Feit.CuspidalWholeCarrierLocalR33
import Feit.OrdinaryFieldOriginalBaseExplicitR33

/-! Globalize the genuine signed family on the whole original group, with
one prescribed root fixed before the local models. The triality application
uses period3f and q0=p^(3f); no local return is a source assumption. -/
noncomputable section
namespace Feit.CuspidalWholeCarrierGlobalR33
set_option Elab.async false
open NumberField IsDedekindDomain CyclicAutomorphismAmbient
open OrdinaryFieldLocalGlobalUpperR32 OrdinaryFieldOriginalBaseExplicitR33
open LocalCyclotomicRestrictionR29 (localRestriction)
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier lowerNormal)

variable {S : Type*} [Group S] [Fintype S] (phi : MulAut S)
  (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
  (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K)
  (alpha : cyclotomicClosureˣ) (chi : Irr S)
  (hchiK : chi.field ≤ K) (hinv : ∀ s, chi (phi s) = chi s)
  (r : ℕ) (horder : orderOf phi = r) (p : ℕ) (hp : p.Prime)
  (b xi q0 : Kˣ) (a : ℤ) (hb : b = xi * q0 ^ a)
  (hq : (q0 : K) = (p : K) ^ r)
  (halpha : (((alpha : cyclotomicClosure) : ℂ) ^ r) = ((xi : K) : ℂ))
  (models : Models phi K hK hI alpha)
  (hA : BrauerRealisationInput (Ambient phi))

local notation "E" => coefficientField phi K hK hI alpha
local notation "Base" => baseField phi K hK hI alpha
local notation "iK" => localBaseEmbedding phi K hK hI alpha
local notation "HL" => carrier phi (⊤ : Subgroup S) 1
local notation "NL" => Subgroup.subgroupOf (lower phi (⊤ : Subgroup S)) (HL)

attribute [local instance] G2CoxeterLocalModelR29.completionCharZero
  G2CoxeterLocalModelR29.closureCharZero

include hchiK hinv horder hp hb hq halpha in
theorem exists_returns
    (hHL : BrauerRealisationInput (HL)) (hNL : BrauerRealisationInput (NL))
    (hQL : letI := lowerNormal phi (⊤ : Subgroup S) 1 (CuspidalWholeCarrierLocalR33.top_stable phi) (Subgroup.one_mem _)
      BrauerRealisationInput ((HL) ⧸ (NL)))
    (D : ∀ v : Places phi K hK hI alpha,
      ¬v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) →
      CuspidalSignedFrobeniusFamilyR29.Data (v.adicCompletion Base) S phi r
        (Units.map (iK v).toMonoidHom b) (Units.map (iK v).toMonoidHom q0)
        (CuspidalWholeCarrierLocalR33.localValues K (iK v) chi hchiK))
    (hcompare : ∀ (v : Places phi K hK hI alpha),
      ¬v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) →
      ∀ (j : cyclotomicClosure →ₐ[ℚ] (models v).closure),
      (∀ x : E, j (IntermediateField.inclusion
        (finiteAmbient phi K hK hI alpha).toAmbient.field_le_closure x) =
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
  apply OrdinaryFieldLocalGlobalUpperR32.exists_returns phi K hK hI alpha chi models
    hA p hp r horder hchiK hinv hpower
  intro v hv j hj
  have hcompat := base_compatibility phi K hK hI alpha v (models v) j hj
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
    a hblocal (p : v.adicCompletion Base) hplocal hqlocal (D v hv) alpha hroot hpower
    hA hHL hNL hQL (hcompare v hv j hj)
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
end Feit.CuspidalWholeCarrierGlobalR33
