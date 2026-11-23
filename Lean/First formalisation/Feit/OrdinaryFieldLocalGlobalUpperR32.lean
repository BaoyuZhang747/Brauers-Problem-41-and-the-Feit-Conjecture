import Feit.G2CoxeterLocalModelR29

/-! Internal ordinary-period local/global composition. The HC witness below
is supplied by the toral/non-toral corollaries in the original caller, never
by a new published source predicate. One alpha and one finite field E are
fixed before the places and coefficient automorphisms. -/
noncomputable section
namespace Feit.OrdinaryFieldLocalGlobalUpperR32
open NumberField IsDedekindDomain CyclicAutomorphismAmbient
open LocalGlobalFiniteCharacterReturns
set_option Elab.async false

section Local
variable {S : Type*} [Group S] [Finite S] (phi : MulAut S) (chi : Irr S)
  (E : IntermediateField ℚ ℂ) [NumberField E]
  (B : IntermediateField ℚ E) [NumberField B]
  {v : HeightOneSpectrum (𝓞 B)} (M : CyclotomicLocalKummer.LocalModel B E v)

local instance closureCharZero : CharZero M.closure :=
  charZero_of_injective_ringHom M.coefficientEmbedding.injective

variable  (hE : E ≤ cyclotomicClosure) (j : cyclotomicClosure →ₐ[ℚ] M.closure)
  (hj : ∀ x : E, j (IntermediateField.inclusion hE x) = M.coefficientEmbedding x)
  (hvalues : ∀ Z : Irr (Ambient phi), Z.field ≤ E)
  (alpha : cyclotomicClosureˣ) (halphaE : ((alpha : cyclotomicClosure) : ℂ) ∈ E)
  (hA : BrauerRealisationInput (Ambient phi))

include hj in
theorem local_returns_of_hc
    (hc : ∃ t : cyclotomicClosureˣ,
      ((t : cyclotomicClosure) : ℂ) = ((alpha : cyclotomicClosure) : ℂ) ∧
      ∃ Z : Irr (Ambient phi), (∀ s, Z (SemidirectProduct.inl s) = chi s) ∧
        ∀ tau : M.closure ≃ₐ[v.adicCompletion B] M.closure,
          ∃ ell : Subgroup.zpowers phi →* ℂˣ,
            Irr.galoisConjugate hA (LocalCyclotomicRestrictionR29.localRestriction j tau) Z =
              Z.twist (ell.comp (SemidirectProduct.rightHom :
                Ambient phi →* Subgroup.zpowers phi)) ∧
            j (LinearCharacterGalois.closure ell (generatorAut phi) : cyclotomicClosure) =
              tau (j (t : cyclotomicClosure)) / j (t : cyclotomicClosure)) :
    M.LocalReturns
      (fun Z : CharacterExtensions (normal phi) (normalCharacter phi chi) =>
        value E Z.val (hvalues Z.val))
      (unit E alpha halphaE : E)
      (CyclicKummerCharacterEquations.exponent (normal phi) (generator phi)
        (generator_spans phi)) := by
  classical
  obtain ⟨t, ht, Z, hZ, hreturn⟩ := hc
  have ht' : t = alpha := by
    apply Units.ext
    exact Subtype.ext ht
  subst t
  let Y : CharacterExtensions (normal phi) (normalCharacter phi chi) := ⟨Z, by
    intro n
    obtain ⟨s, rfl⟩ := (normalEquiv phi).surjective n
    simpa only [normalEquiv_val, normalCharacter_apply, MulEquiv.symm_apply_apply] using hZ s⟩
  choose line hline hratio using hreturn
  let ell := fun tau => (LinearCharacterGalois.closure (line tau)).comp
    (quotientEquiv phi).toMonoidHom
  have hell : ∀ tau, ell tau (generator phi) = CyclotomicKummerCocycle.ratio alpha
      (LocalCyclotomicRestrictionR29.localRestriction j tau) := by
    intro tau
    apply Units.ext
    apply j.injective
    change j (LinearCharacterGalois.closure (line tau) (generatorAut phi) :
      cyclotomicClosure) = _
    rw [CyclotomicKummerCocycle.ratio_val]
    change j (LinearCharacterGalois.closure (line tau) (generatorAut phi) :
      cyclotomicClosure) = j (LocalCyclotomicRestrictionR29.localRestriction j tau
        (alpha : cyclotomicClosure) / alpha)
    rw [LocalCyclotomicRestrictionR29.localRestriction_ratio]
    exact hratio tau
  have hreturn' : ∀ tau,
      Irr.galoisConjugate hA (LocalCyclotomicRestrictionR29.localRestriction j tau) Y.val =
        Y.val.twist ((CuspidalSignedVirtualBridgeR29.complexLine (ell tau)).comp
          (QuotientGroup.mk' (normal phi))) := by
    intro tau
    have he : (CuspidalSignedVirtualBridgeR29.complexLine (ell tau)).comp
        (QuotientGroup.mk' (normal phi)) =
        (line tau).comp (SemidirectProduct.rightHom :
          Ambient phi →* Subgroup.zpowers phi) := by
      apply MonoidHom.ext
      intro x
      apply Units.ext
      change (((LinearCharacterGalois.closure (line tau)
        (quotientEquiv phi (QuotientGroup.mk' (normal phi) x)) :
        cyclotomicClosure) : ℂ)) = (line tau x.right : ℂ)
      rw [quotientEquiv_mk, LinearCharacterGalois.closure_coe]
    change Irr.galoisConjugate hA _ Z = Z.twist _
    rw [he]
    exact hline tau
  exact G2CoxeterLocalModelR29.localReturns_of_return E B M hE j hj
    (normal phi) (normalCharacter phi chi) hvalues (generator phi) (generator_spans phi)
    alpha halphaE hA Y ell hell hreturn'
end Local

section Global
variable {S : Type*} [Group S] [Finite S] (phi : MulAut S)
  (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
  (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K)

def fieldCase (n : ℕ) : LocalGlobalSourceAmbient.FieldCase n K := Or.inr (Or.inl hI)

def finiteAmbient (alpha : cyclotomicClosureˣ) :=
  LocalGlobalSourceAmbient.ambient (Ambient phi) K hK (alpha : cyclotomicClosure)
    (Nat.card (Ambient phi ⧸ normal phi)) Nat.card_pos
    (LocalGlobalSemidirectTheorem.quotientFieldCase phi K (fieldCase K hI (orderOf phi)))

abbrev coefficientField (alpha : cyclotomicClosureˣ) : IntermediateField ℚ ℂ :=
  (finiteAmbient phi K hK hI alpha).toAmbient.field

abbrev baseField (alpha : cyclotomicClosureˣ) :
    IntermediateField ℚ (coefficientField phi K hK hI alpha) :=
  IntermediateField.restrict (finiteAmbient phi K hK hI alpha).base_le

abbrev Places (alpha : cyclotomicClosureˣ) :=
  HeightOneSpectrum (𝓞 (baseField phi K hK hI alpha))

def Models (alpha : cyclotomicClosureˣ) :=
  ∀ v : Places phi K hK hI alpha,
    CyclotomicLocalKummer.LocalModel (baseField phi K hK hI alpha)
      (coefficientField phi K hK hI alpha) v

theorem places_above_prime_finite (B : Type*) [Field B] [NumberField B]
    (p : ℕ) (hp : p.Prime) :
    {v : HeightOneSpectrum (𝓞 B) | v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})}.Finite := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have h := Set.Finite.preimage HeightOneSpectrum.asIdeal_injective.injOn
    (IsDedekindDomain.primesOver_finite (Ideal.span {(p : ℤ)}) (𝓞 B))
  apply h.subset
  intro v hv
  exact ⟨v.isPrime, hv⟩

variable (alpha : cyclotomicClosureˣ) (chi : Irr S)
  (models : Models phi K hK hI alpha)
  (hA : BrauerRealisationInput (Ambient phi))

local notation "D" => finiteAmbient phi K hK hI alpha
local notation "E" => coefficientField phi K hK hI alpha
local notation "Base" => baseField phi K hK hI alpha

local instance modelCharZero (v : Places phi K hK hI alpha) : CharZero (models v).closure :=
  charZero_of_injective_ringHom (models v).coefficientEmbedding.injective

/-- Internal composition: the original HC caller discharges hc at every
eligible prescribed model. No local return is a new source input. -/
theorem exists_returns (p : ℕ) (hp : p.Prime) (f : ℕ) (horder : orderOf phi = f)
    (hchi : chi.field ≤ K) (hinv : ∀ s, chi (phi s) = chi s)
    (hpower : (((alpha : cyclotomicClosure) : ℂ) ^ f) ∈ K)
    (hc : ∀ (v : Places phi K hK hI alpha),
      ¬v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) →
      ∀ (j : cyclotomicClosure →ₐ[ℚ] (models v).closure),
      (∀ x : E, j (IntermediateField.inclusion (D).toAmbient.field_le_closure x) =
        (models v).coefficientEmbedding x) →
      ∃ t : cyclotomicClosureˣ,
        ((t : cyclotomicClosure) : ℂ) = ((alpha : cyclotomicClosure) : ℂ) ∧
        ∃ Z : Irr (Ambient phi), (∀ s, Z (SemidirectProduct.inl s) = chi s) ∧
          ∀ tau : (models v).closure ≃ₐ[v.adicCompletion Base] (models v).closure,
            ∃ ell : Subgroup.zpowers phi →* ℂˣ,
              Irr.galoisConjugate hA (LocalCyclotomicRestrictionR29.localRestriction j tau) Z =
                Z.twist (ell.comp (SemidirectProduct.rightHom :
                  Ambient phi →* Subgroup.zpowers phi)) ∧
              j (LinearCharacterGalois.closure ell (generatorAut phi) : cyclotomicClosure) =
                tau (j (t : cyclotomicClosure)) / j (t : cyclotomicClosure)) :
    ∃ Z : Irr (Ambient phi), (∀ s, Z (SemidirectProduct.inl s) = chi s) ∧
      ∀ tau : (IntermediateField.restrict hK).fixingSubgroup,
        ∃ ell : Ambient phi ⧸ normal phi →* ℂˣ,
          Irr.galoisConjugate hA tau.val Z = Z.twist (ell.comp (QuotientGroup.mk' (normal phi))) ∧
          (ell (generator phi) : ℂ) =
            ((tau.val (alpha : cyclotomicClosure) / alpha : cyclotomicClosure) : ℂ) := by
  classical
  have hmem : ((alpha : cyclotomicClosure) ^ orderOf phi : ℂ) ∈ K := by
    simpa only [horder, IntermediateField.coe_pow] using hpower
  let excluded := (places_above_prime_finite Base p hp).toFinset
  apply LocalGlobalSemidirectTheorem.exists_returns phi chi K hK hchi alpha hmem
    (fieldCase K hI (orderOf phi)) hA hinv excluded models
  · intro v hv
    have hvp : ¬v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
      intro h
      exact hv ((places_above_prime_finite Base p hp).mem_toFinset.mpr h)
    obtain ⟨j, hj⟩ := G2CoxeterLocalModelR29.exists_coefficient_embedding E Base
      (models v) (D).toAmbient.field_le_closure
    exact local_returns_of_hc phi chi E Base (models v) (D).toAmbient.field_le_closure j hj
      (D).toAmbient.character_field_le alpha (D).parameter_mem hA (hc v hvp j hj)
  · exact Or.inl (Or.inr hI)
end Global
end Feit.OrdinaryFieldLocalGlobalUpperR32
