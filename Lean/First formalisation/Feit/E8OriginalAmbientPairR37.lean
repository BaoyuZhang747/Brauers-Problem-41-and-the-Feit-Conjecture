import Feit.E8ProductCarrierLineR37
import Feit.E8CommonReturnPairR37
import Feit.CyclicAutomorphismAmbient

/-! The E8 final native join consumes the upper extension already returned by
the toral or half-integral theorem and constructs the product line once.
Its generator return is converted to that same line's return. No cyclicity
or faithfulness of the product subgroup is assumed. -/
noncomputable section
namespace Feit.E8OriginalAmbientPairR37
open CyclicNormCarrier

variable {S G H : Type*} [Group S] [Finite S] [Group G] [Group H]
  (phi : MulAut S)
local notation "A" => CyclicAutomorphismAmbient.Ambient phi
local notation "N" => CyclicAutomorphismAmbient.normal phi

/-- The exact same upper trace, lower line, generator values and lower field
survive the native common-return construction on the original ambient. -/
theorem exists_original_pair
    (chi : Irr S) (Z : Irr A)
    (hZ : ∀ s, Z (SemidirectProduct.inl s) = chi s)
    (L : Subgroup A) (h : A) (hLN : L ≤ N)
    (hc : h ∈ Subgroup.centralizer (L : Set A))
    (f : ℕ) (hperiod : period N h = f)
    (hq : QuotientGroup.mk' N h = CyclicAutomorphismAmbient.generator phi)
    (e : G × H ≃* L) (g : G) (y : H)
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (hy : ∀ x, x ∈ Subgroup.zpowers y)
    (t n : ℕ) (ht : 0 < t) (hn : 0 < n)
    (hgo : orderOf g = t) (hyo : orderOf y = n)
    (hpower : h ^ f = (e (g, 1) : A))
    (xi zeta : ℂˣ) (hxi : IsPrimitiveRoot (xi : ℂ) t)
    (hzeta : IsPrimitiveRoot (zeta : ℂ) n)
    (alphaUnit : cyclotomicClosureˣ)
    (halpha : (Units.map cyclotomicClosure.subtype.toMonoidHom alphaUnit) ^ f = xi)
    (hK : cyclotomicField (Nat.lcm t n) ≤ cyclotomicClosure)
    (hB : BrauerRealisationInput A)
    (hC : Subgroup.centralizer (N : Set A) = ⊥) (hproper : L < N)
    (hupper : ∀ tau : (IntermediateField.restrict hK).fixingSubgroup,
      ∃ ell : A ⧸ N →* ℂˣ,
        Irr.galoisConjugate hB tau.val Z = Z.twist (ell.comp (QuotientGroup.mk' N)) ∧
        (ell (CyclicAutomorphismAmbient.generator phi) : ℂ) =
          ((tau.val (alphaUnit : cyclotomicClosure) / alphaUnit : cyclotomicClosure) : ℂ)) :
    ∃ mu : carrier L h →* ℂˣ,
    ∃ P : CyclotomicMatchedPairData N (carrier L h)
      (chi.realization.pullbackOfEquiv (CyclicAutomorphismAmbient.normalEquiv phi).symm)
      (conjugationImage N),
      mu (generator L h) = Units.map cyclotomicClosure.subtype.toMonoidHom alphaUnit ∧
      mu (Subgroup.inclusion (le_carrier L h) (e (g, 1))) = xi ∧
      mu (Subgroup.inclusion (le_carrier L h) (e (1, y))) = zeta ∧
      P.alpha.field = cyclotomicField (Nat.lcm t n) ∧ P.lowerDimension = 1 ∧
      (∀ a : A, (P.upper.character a : ℂ) = Z a) ∧
      (∀ u : carrier L h, (P.lower.character u : ℂ) = (mu u : ℂ)) := by
  let U := carrier L h
  let theta := chi.realization.pullbackOfEquiv (CyclicAutomorphismAmbient.normalEquiv phi).symm
  obtain ⟨mu, hmugen, hmug, hmuy, hmuK, hline⟩ :=
    E8ProductCarrierLineR37.exists_same_product_line N L h hLN hc f hperiod e g y hg hy
      t n ht hn hgo hyo hpower xi zeta
      (Units.map cyclotomicClosure.subtype.toMonoidHom alphaUnit) hxi hzeta halpha
  have hp : h ^ period N h ∈ L := by
    rw [hperiod, hpower]
    exact (e (g, 1)).property
  have hinter : N ⊓ U = L :=
    (inf_comm N U).trans (CyclicNormCarrier.intersection N L h hLN hc hp)
  let lowerLine : (N ⊓ U : Subgroup A) →* ℂˣ :=
    mu.comp (Subgroup.inclusion (show N ⊓ U ≤ U from inf_le_right))
  let lowerChar := OrdinaryIrreducibleCharacter.ofLinearCharacter lowerLine
  let eL : (N ⊓ U : Subgroup A) ≃* L := MulEquiv.subgroupCongr hinter
  have hchar : lowerChar.character =
      (fun l : L => (mu (Subgroup.inclusion (le_carrier L h) l) : ℂ)) ∘ eL := by
    funext x
    rw [OrdinaryIrreducibleCharacter.ofLinearCharacter_character]
    rfl
  have hfield : lowerChar.field = cyclotomicField (Nat.lcm t n) := by
    rw [OrdinaryIrreducibleCharacter.field, hchar,
      characterField_comp_eq_of_surjective _ eL eL.surjective, hmuK]
  have hX : ∀ s : N, Z.realization.character s.val = theta.character s := by
    intro s
    obtain ⟨x, rfl⟩ := (CyclicAutomorphismAmbient.normalEquiv phi).surjective s
    calc
      Z.realization.character (CyclicAutomorphismAmbient.normalEquiv phi x : A) =
          Z (SemidirectProduct.inl x) := congrFun Z.realization_character _
      _ = chi x := hZ x
      _ = theta.character (CyclicAutomorphismAmbient.normalEquiv phi x) := by
        change chi x = chi.realization.character
          ((CyclicAutomorphismAmbient.normalEquiv phi).symm
            (CyclicAutomorphismAmbient.normalEquiv phi x))
        rw [MulEquiv.symm_apply_apply, Irr.realization_character]
  have hgen : Subgroup.zpowers (QuotientGroup.mk' N h) = ⊤ := by
    rw [hq]
    apply top_unique
    intro x _
    exact CyclicAutomorphismAmbient.generator_spans phi x
  have hcover : N ⊔ U = ⊤ := CyclicNormCarrier.ambient_cover N L h hgen
  have hlowerproper : N ⊓ U < N := by rw [hinter]; exact hproper
  have hclosure : LinearCharacterGalois.closure mu (generator L h) = alphaUnit := by
    apply Units.ext
    apply Subtype.ext
    rw [LinearCharacterGalois.closure_coe, hmugen]
    rfl
  obtain ⟨P, hPalpha, hPdim, hPupper, hPlower⟩ :=
    E8CommonReturnPairR37.exists_same_pair N U theta Z.realization hX mu lowerChar
      (fun m => (OrdinaryIrreducibleCharacter.ofLinearCharacter_character lowerLine m).symm)
      hC hcover hlowerproper hB (by
        intro sigma hfix
        have hfixK : FixesFieldInCyclotomicClosure (cyclotomicField (Nat.lcm t n)) sigma := by
          rw [← hfield]
          exact hfix
        let tau : (IntermediateField.restrict hK).fixingSubgroup := ⟨sigma,
          (IntermediateField.mem_fixingSubgroup_iff _ sigma).mpr
            ((fixesFieldInCyclotomicClosure_iff hK sigma).mp hfixK)⟩
        obtain ⟨ell, hZreturn, hell⟩ := hupper tau
        have hell' : ell (QuotientGroup.mk' N h) = CyclotomicKummerCocycle.complexRatio
            (LinearCharacterGalois.closure mu (generator L h)) sigma := by
          apply Units.ext
          rw [hq, hclosure]
          have htau : tau.val = sigma := rfl
          rw [htau] at hell
          have hmap : ((CyclotomicKummerCocycle.complexRatio alphaUnit sigma : ℂˣ) : ℂ) =
              ((CyclotomicKummerCocycle.ratio alphaUnit sigma : cyclotomicClosure) : ℂ) := rfl
          have hratio := congrArg (fun v : cyclotomicClosure => (v : ℂ))
            (CyclotomicKummerCocycle.ratio_val alphaUnit sigma)
          exact hell.trans (hmap.trans hratio).symm
        refine ⟨ell, ?_, hline sigma hfixK ell hell'⟩
        simpa only [Irr.ofOrdinary_realization] using hZreturn)
  refine ⟨mu, P, hmugen, hmug, hmuy, ?_, hPdim, ?_, hPlower⟩
  · rw [hPalpha]
    exact hfield
  · intro a
    exact (hPupper a).trans (congrFun Z.realization_character a)

end Feit.E8OriginalAmbientPairR37
