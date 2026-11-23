import Feit.HigherBSingletonOriginalLowerR55
import Feit.E7DiagonalUpperExponentR38
import Feit.E7DiagonalCarrierReturnsR38

/-! The singleton's same-X, same-h and same-Y common return. The field of
the restriction of the ACTUAL Y to the full normalized B0 is derived from
its already constructed square-torus restriction and trivial third torus.
The upper phase is then selected first, and the original norm/lower factory
is called exactly once at that phase. No Candidate on B0, second lower line
or return outcome is assumed. The prescribed X and its two upper bounds
remain an explicit unpublished original connection; raw upper construction,
full actor, actual cover and family population are separate. -/
noncomputable section
set_option Elab.async false
namespace Feit.HigherBSingletonOriginalReturnsR55
open Matrix FiniteFrobeniusFixedFieldR6 FiniteFieldFixedMatricesR3
open HigherBSingletonShortRootR54 HigherBSingletonCoreLineR54
open HigherBSingletonPrimeTorusLineR54 HigherBSingletonNormalizedLowerR54
open HigherBSingletonAmbientNormLiftR54 HigherBSingletonOriginalLowerR55
open CyclicComplexPairingR3 CyclicNormCarrier
open scoped MatrixGroups

section BaseField
variable {F E k A : Type} [Field F] [Field E] [Algebra F E]
  [Field k] [Finite k] [Group A] [Finite A]
  (f : F →+* k) (b : Module.Basis (Fin 2) F E)
  (iota : GL (Fin 3) k × (shortHom (F := k)).range →* A) (d : Eˣ)

/-- The actual lower extension has no extra field on the full third torus.
This uses the same betaM and Y, without choosing a new base character. -/
theorem lower_base_field (h : A) (K : IntermediateField ℚ ℂ)
    (betaM : (lowerMap f b iota d).range →* ℂˣ)
    (hbetaM : characterField (fun x => (betaM x : ℂ)) ≤ K)
    (Y : carrier (base f b iota d) h →* ℂˣ)
    (hYM : ∀ x, Y (Subgroup.inclusion
      ((lower_le_base f b iota d).trans (le_carrier _ _)) x) = betaM x)
    (hYT : ∀ t, Y ⟨torusMap f b iota d t,
      le_carrier _ _
        ((show (torusMap f b iota d).range ≤ base f b iota d from le_sup_right)
          ⟨t,rfl⟩)⟩ = 1) :
    characterField (fun z : base f b iota d =>
      (Y (Subgroup.inclusion (le_carrier _ _) z) : ℂ)) ≤ K := by
  apply characterField_le_iff.mpr
  intro z
  have hz : (z : A) ∈ (fullMap f b iota d).range := by
    rw [← base_eq_range]
    exact z.property
  obtain ⟨⟨t, a⟩, he⟩ := hz
  let cM : (lowerMap f b iota d).range :=
    ⟨coreMap f b iota d a, ⟨((1 : Squares (k := k)), a), rfl⟩⟩
  let cH : carrier (base f b iota d) h :=
    Subgroup.inclusion ((lower_le_base f b iota d).trans (le_carrier _ _)) cM
  let tH : carrier (base f b iota d) h :=
    ⟨torusMap f b iota d t,
      le_carrier _ _
        ((show (torusMap f b iota d).range ≤ base f b iota d from le_sup_right)
          ⟨t,rfl⟩)⟩
  have heH : Subgroup.inclusion (le_carrier (base f b iota d) h) z = cH * tH := by
    apply Subtype.ext
    exact he.symm.trans (fullMap_decompose f b iota d t a)
  rw [heH, map_mul, hYM, hYT, mul_one]
  exact hbetaM (mem_characterField _ cM)
end BaseField

private theorem root_value (a j : ℕ) :
    Units.map cyclotomicClosure.subtype.toMonoidHom
      (CyclicNormReturnExponent.rootUnit a
        (CanonicalCyclicExtension.primitiveRoot_isPrimitive (8 * 2 ^ a)) ^ j) =
      complexRoot (8 * 2 ^ a) ^ j := by
  rw [map_pow]
  congr 1

variable (F L k : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  [Field k] [Finite k] [Algebra k L] [Algebra.IsAlgebraic k L]
  (m : ℕ) (hcard : Nat.card k = Nat.card F ^ (2 * m))
  [Algebra F k] [Algebra.IsAlgebraic F k]
  {A : Type} [Group A] [Finite A]
  (iota : GL (Fin 3) k × (shortHom (F := k)).range →* A)

/-- Select the phase of the SAME prescribed upper extension, construct its
actual corrected lift/lower line once, and derive their common return on
A/S. A/D alone is cyclic; the full normalized B0 need not be centralized. -/
theorem exists_original_common_return
    (hiota : Function.Injective iota)
    (d : (field F L 2)ˣ) (hd8 : orderOf d = 8)
    (p : ℕ) [CharP k p] (hp : p.Prime) (hodd : Odd p)
    (phi : A)
    (hfield : ∀ g : GL (Fin 3) k,
      phi * iota (g, 1) =
        iota (GeneralLinearGroup.map (qFrobeniusEquiv F k).toRingHom g, 1) * phi)
    (hroot : ∀ t : k,
      phi * iota (1, (shortHom (F := k)).rangeRestrict (Multiplicative.ofAdd t)) =
        iota (1, (shortHom (F := k)).rangeRestrict
          (Multiplicative.ofAdd (qFrobeniusEquiv F k t))) * phi)
    (hphi : phi ^ (2 * m) = 1)
    (S D : Subgroup A) [S.Normal] [D.Normal] (hSD : S ≤ D)
    (hSL : ∀ M : SL(3, k), iota (SpecialLinearGroup.toGL M, 1) ∈ S)
    (hBD : base (coefficient F L k m hcard) (basis F L 2 (by decide)) iota d ≤ D)
    (hperiod : period D phi = 2 * m)
    (hgen : ∀ q : A ⧸ D, q ∈ Subgroup.zpowers (QuotientGroup.mk' D phi))
    (a r : ℕ) (hsr : 2 * m = 2 ^ a * r)
    (rho : Irr S) (X : CharacterExtensions S rho) (hA : BrauerRealisationInput A)
    (hX : X.val.field ≤ cyclotomicField (8 * 2 ^ a * p))
    (hvalues : ∀ z : (D ⊔ Subgroup.zpowers (phi ^ (2 ^ a)) : Subgroup A),
      X (z : A) ∈ cyclotomicField (8 * p)) :
    ∃ j : Fin (2 ^ a), ∃ x : kˣ,
      let h := ambientTorus F L k m hcard iota (x, 1) * phi
      let f := coefficient F L k m hcard
      let b := basis F L 2 (by decide)
      h * phi⁻¹ ∈ S ∧
      QuotientGroup.mk' D h = QuotientGroup.mk' D phi ∧
      h ^ (2 ^ a * r) = primeTorus F L k m hcard iota d ^ (r * (j : ℕ)) ∧
      carrier (base f b iota d) h ⊓ D = base f b iota d ∧
      ∃ betaM : (lowerMap f b iota d).range →* ℂˣ,
        characterField (fun z => (betaM z : ℂ)) = cyclotomicField (8 * p) ∧
        ∃ Y : carrier (base f b iota d) h →* ℂˣ,
          (∀ z, Y (Subgroup.inclusion
            ((lower_le_base f b iota d).trans (le_carrier _ _)) z) = betaM z) ∧
          Y (generator (base f b iota d) h) = complexRoot (8 * 2 ^ a) ^ (j : ℕ) ∧
          (∀ t, Y ⟨torusMap f b iota d t,
            le_carrier _ _
              ((show (torusMap f b iota d).range ≤ base f b iota d from le_sup_right)
                ⟨t,rfl⟩)⟩ = 1) ∧
          (∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
            FixesFieldInCyclotomicClosure (cyclotomicField (8 * p)) sigma →
            ∃ ellS : A ⧸ S →* ℂˣ,
              Irr.galoisConjugate hA sigma X.val =
                X.val.twist (ellS.comp (QuotientGroup.mk' S)) ∧
              LinearCharacterGalois.coefficient sigma Y =
                (ellS.comp ((QuotientGroup.mk' S).comp
                  (carrier (base f b iota d) h).subtype)) * Y) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  have h8 : Nat.Coprime 8 p := by simpa using hodd.coprime_two_left.pow_left 3
  have hquot : Nat.card (A ⧸ D) = 2 ^ a * r := by
    exact (orderOf_eq_card_of_forall_mem_zpowers hgen).symm.trans (hperiod.trans hsr)
  obtain ⟨j, hj⟩ := E7DiagonalUpperExponentR38.exists_same_upper_exponent
    S D hSD rho X hA phi a 8 r p hgen hquot (by decide) hodd h8 hX hvalues
  obtain ⟨x, hx, hcoset, hpower, hinter, betaM, hbetaM, Y, hYM, hYh, hYT⟩ :=
    exists_original_lower F L k m hcard iota hiota d hd8 p hp hodd
      phi hfield hroot hphi S D hSD hSL hBD hperiod (2 ^ a) r j
      (by positivity) hsr
  let h := ambientTorus F L k m hcard iota (x, 1) * phi
  let f := coefficient F L k m hcard
  let b := basis F L 2 (by decide)
  let betaB := Y.comp (Subgroup.inclusion (le_carrier (base f b iota d) h))
  have hbetaB : characterField (fun z => (betaB z : ℂ)) ≤ cyclotomicField (8 * p) :=
    lower_base_field f b iota d h _ betaM hbetaM.le Y hYM hYT
  refine ⟨j, x, hx, hcoset, hpower, hinter, betaM, hbetaM, Y, hYM, hYh, hYT, ?_⟩
  intro sigma hfix
  obtain ⟨ellD, hupper, hphase⟩ := hj sigma hfix
  have hbeta : LinearCharacterGalois.coefficient sigma betaB = betaB := by
    apply MonoidHom.ext
    intro z
    apply Units.ext
    rw [LinearCharacterGalois.coefficient_coe]
    have he := hfix (LinearCharacterGalois.closure betaB z : cyclotomicClosure)
      (by rw [LinearCharacterGalois.closure_coe]; exact hbetaB (mem_characterField _ z))
    simpa only [LinearCharacterGalois.closure_coe] using
      congrArg (fun q : cyclotomicClosure => (q : ℂ)) he
  have hrootvalue : Y (generator (base f b iota d) h) =
      Units.map cyclotomicClosure.subtype.toMonoidHom
        (CyclicNormReturnExponent.rootUnit a
          (CanonicalCyclicExtension.primitiveRoot_isPrimitive (8 * 2 ^ a)) ^ (j : ℕ)) :=
    hYh.trans (root_value a j).symm
  have hlower := E7DiagonalCarrierReturnsR38.coefficient_return
    D (base f b iota d) h hBD betaB _ Y (fun _ => rfl) hrootvalue sigma ellD hbeta
      (by rw [hcoset]; exact hphase)
  let q : A ⧸ S →* A ⧸ D := QuotientGroup.map S D (MonoidHom.id A) hSD
  have heq : (ellD.comp q).comp (QuotientGroup.mk' S) =
      ellD.comp (QuotientGroup.mk' D) := by ext z; rfl
  have heqH : (ellD.comp q).comp ((QuotientGroup.mk' S).comp
      (carrier (base f b iota d) h).subtype) =
      ellD.comp ((QuotientGroup.mk' D).comp (carrier (base f b iota d) h).subtype) := by
    ext z
    rfl
  refine ⟨ellD.comp q, ?_, ?_⟩
  · rw [heq]
    exact hupper
  · rw [heqH]
    exact hlower

end Feit.HigherBSingletonOriginalReturnsR55
