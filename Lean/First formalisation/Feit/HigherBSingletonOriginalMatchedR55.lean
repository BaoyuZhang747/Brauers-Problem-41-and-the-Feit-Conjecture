import Feit.HigherBSingletonOriginalUpperReturnsR55
import Feit.CyclotomicMatchedConstructor
import Feit.QuotientCharacterCommonReturnR11
import Feit.CyclotomicLinearCharacter

/-! The singleton's actual spinor kernel and corrected ambient supplement
are joined to the SAME upper/lower characters. The upper factory is called
once, and no subgroup intersection, matched pair, field or return outcome
is a public premise. Root/spinor interpretation, faithful ambient action,
theta/series applicability and original family population remain INTERNAL.
This module supplies the actual conjugation-image pair; equality with the
entire character stabilizer and cover population remain separate. -/
noncomputable section
set_option Elab.async false
namespace Feit.HigherBSingletonOriginalMatchedR55
open Matrix NumberField CyclicSemidirectDetectorGeometry E7RationalSeriesBasicSetR44
open FiniteFrobeniusFixedFieldR6 FiniteFieldFixedMatricesR3
open HigherBSingletonShortRootR54 HigherBSingletonCoreLineR54
open HigherBSingletonPrimeTorusLineR54 HigherBSingletonNormalizedLowerR54
open HigherBSingletonAmbientNormLiftR54 HigherBSingletonOriginalLowerR55
open CyclicComplexPairingR3 CyclicNormCarrier
open scoped MatrixGroups

section Geometry
variable {F E k A : Type} [Field F] [Field E] [Algebra F E]
  [Field k] [Finite k] [Group A] [Finite A]

private theorem geometry_from_spinor
    (f : F →+* k) (b : Module.Basis (Fin 2) F E)
    (iota : GL (Fin 3) k × (shortHom (F := k)).range →* A)
    (d : Eˣ) (p : ℕ) [CharP k p] (hodd : Odd p)
    (S D H : Subgroup A) [S.Normal] (hSD : S ≤ D)
    (hiotaD : ∀ v, iota v ∈ D)
    (spinor : D →* OddOrthogonalSpinorTorusR34.SquareClasses k)
    (hspin : ∀ g : GL (Fin 3) k,
      spinor ⟨iota (g, 1), hiotaD _⟩ =
        QuotientGroup.mk' (Squares (k := k)) (GeneralLinearGroup.det g))
    (hkernel : spinor.ker = S.subgroupOf D)
    (phi h : A) (hsplit : D.IsComplement' (Subgroup.zpowers phi))
    (hHD : H ⊓ D = base f b iota d)
    (hh : h ∈ H) (hcoset : h * phi⁻¹ ∈ S)
    (hnoncomm : ¬ IsMulCommutative S)
    (hfaithful : Function.Injective (conjugationAction S)) :
    S ⊓ H = (lowerMap f b iota d).range ∧ MatchedPairGeometry S H := by
  classical
  let iD := iota.codRestrict D hiotaD
  have hk (z : D) : spinor z = 1 ↔ (z : A) ∈ S := by
    change z ∈ spinor.ker ↔ z ∈ S.subgroupOf D
    rw [hkernel]
  have hi := original_kernel_intersection f b iD spinor hspin d p hodd
  have hBS : base f b iota d ⊓ S = (lowerMap f b iota d).range := by
    rw [base_eq_range]
    apply le_antisymm
    · rintro y ⟨⟨x, rfl⟩, hx⟩
      have hm : fullMap f b iD d x ∈ (lowerMap f b iD d).range :=
        hi.le ⟨⟨x, rfl⟩, (hk _).mpr hx⟩
      obtain ⟨z, hz⟩ := hm
      exact ⟨z, congrArg Subtype.val hz⟩
    · rintro y ⟨x, rfl⟩
      have hm := hi.ge (show lowerMap f b iD d x ∈
        (lowerMap f b iD d).range from ⟨x, rfl⟩)
      exact ⟨⟨(x.1.val, x.2), rfl⟩, (hk _).mp hm.2⟩
  have hI : S ⊓ H = (lowerMap f b iota d).range := by
    rw [← hBS, ← hHD]
    ext x
    constructor
    · rintro ⟨hs, hh⟩
      exact ⟨⟨hh, hSD hs⟩, hs⟩
    · rintro ⟨⟨hh, _⟩, hs⟩
      exact ⟨hs, hh⟩
  have hBH : base f b iota d ≤ H := by rw [← hHD]; exact inf_le_left
  have hcoverD : D ≤ S ⊔ H := by
    intro z hz
    obtain ⟨t, ht⟩ := QuotientGroup.mk_surjective (spinor ⟨z, hz⟩)
    let v : D := fullMap f b iD d (t, 1)
    have hv : spinor v = spinor ⟨z, hz⟩ :=
      (fullMap_spinor f b iD spinor hspin d p hodd (t, 1)).trans ht
    have hrem : z * (v : A)⁻¹ ∈ S := (hk (⟨z, hz⟩ * v⁻¹)).mp (by
      rw [map_mul, map_inv, hv, mul_inv_cancel])
    have hvH : (v : A) ∈ H := hBH (by
      rw [base_eq_range]
      exact ⟨(t, 1), rfl⟩)
    have hm := (S ⊔ H).mul_mem
      ((show S ≤ S ⊔ H from le_sup_left) hrem)
      ((show H ≤ S ⊔ H from le_sup_right) hvH)
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using hm
  have hphi : phi ∈ S ⊔ H := by
    have hm := (S ⊔ H).mul_mem
      ((S ⊔ H).inv_mem ((show S ≤ S ⊔ H from le_sup_left) hcoset))
      ((show H ≤ S ⊔ H from le_sup_right) hh)
    simpa only [_root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one] using hm
  have hcover : S ⊔ H = ⊤ := by
    apply top_unique
    rw [← hsplit.sup_eq_top]
    exact sup_le hcoverD (Subgroup.zpowers_le.mpr hphi)
  have hproper : (lowerMap f b iota d).range < S := by
    have hle : (lowerMap f b iota d).range ≤ S := by rw [← hI]; exact inf_le_left
    apply lt_of_le_of_ne hle
    intro he
    apply hnoncomm
    refine ⟨⟨fun x y => ?_⟩⟩
    have hx : (x : A) ∈ (lowerMap f b iota d).range := by rw [he]; exact x.property
    have hy : (y : A) ∈ (lowerMap f b iota d).range := by rw [he]; exact y.property
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    apply Subtype.ext
    change (x : A) * y = (y : A) * x
    rw [← hu, ← hv, ← map_mul, ← map_mul, mul_comm' u v]
  have hc (z : Subgroup.centralizer (S : Set A)) : (z : A) = 1 := by
    apply hfaithful
    rw [map_one]
    exact (show z.val ∈ (conjugationAction S).ker by
      rw [conjugationAction_ker]; exact z.property)
  refine ⟨hI, { normal := inferInstance, centralizer_le := ?_, factor := ?_, lower_proper := ?_ }⟩
  · intro z hz
    have hz1 : z = 1 := hc ⟨z, hz⟩
    rw [hz1]
    exact H.one_mem
  · intro z
    have hz : z ∈ S ⊔ H := by rw [hcover]; trivial
    obtain ⟨s, hs, h, hh, he⟩ := Subgroup.mem_sup_of_normal_left.mp hz
    exact ⟨⟨s, hs⟩, ⟨h, hh⟩, he.symm⟩
  · rw [hI]
    exact hproper
end Geometry

section SameCharacters
variable {A : Type} [Group A] [Finite A]

private theorem pair_from_same_characters
    (S H M : Subgroup A) [S.Normal]
    (hI : S ⊓ H = M) (geo : MatchedPairGeometry S H)
    (hfaithful : Function.Injective (conjugationAction S))
    (rho : Irr S) (X : CharacterExtensions S rho)
    (hA : BrauerRealisationInput A)
    (beta : M →* ℂˣ) (Y : H →* ℂˣ)
    (hY : ∀ z : M, Y ⟨(z : A), (hI.ge z.property).2⟩ = beta z)
    (K : IntermediateField ℚ ℂ)
    (hbeta : characterField (fun z => (beta z : ℂ)) = K)
    (hreturns : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure K sigma → ∃ ell : A ⧸ S →* ℂˣ,
        Irr.galoisConjugate hA sigma X.val = X.val.twist (ell.comp (QuotientGroup.mk' S)) ∧
        LinearCharacterGalois.coefficient sigma Y =
          (ell.comp ((QuotientGroup.mk' S).comp H.subtype)) * Y) :
    ∃ P : CyclotomicMatchedPairData S H rho.realization (conjugationImage S),
      P.alpha.field = K ∧
      P.upperDimension = X.val.realization.degree ∧
      HEq P.upper (hA.realise X.val.realization).representation ∧
      P.lowerDimension = 1 ∧ HEq P.lower (CyclotomicLinearCharacter.representation Y) := by
  classical
  let e : (S ⊓ H : Subgroup A) ≃* M := MulEquiv.subgroupCongr hI
  let alpha := OrdinaryIrreducibleCharacter.ofLinearCharacter (beta.comp e.toMonoidHom)
  have hf : alpha.field = K := by
    change characterField alpha.character = K
    have he : alpha.character = (fun z => (beta z : ℂ)) ∘ e := by
      funext z
      exact OrdinaryIrreducibleCharacter.ofLinearCharacter_character _ z
    rw [he, characterField_comp_eq_of_surjective _ _ e.surjective]
    exact hbeta
  let R := (hA.realise X.val.realization).representation
  let L := CyclotomicLinearCharacter.representation Y
  have hR (z : S) : (R.character (z : A) : ℂ) = rho.realization.character z := by
    exact ((hA.realise X.val.realization).affords z).trans
      ((congrFun X.val.realization_character z).trans
        ((X.property z).trans (congrFun rho.realization_character z).symm))
  have hL (z : (S ⊓ H : Subgroup A)) :
      (L.character ⟨(z : A), z.property.2⟩ : ℂ) = alpha.character z := by
    rw [CyclotomicLinearCharacter.character_coe]
    exact (congrArg (fun w : ℂˣ => (w : ℂ)) (hY (e z))).trans
      (OrdinaryIrreducibleCharacter.ofLinearCharacter_character (beta.comp e.toMonoidHom) z).symm
  have hc (z : Subgroup.centralizer (S : Set A)) : (z : A) = 1 := by
    apply hfaithful
    rw [map_one]
    exact (show z.val ∈ (conjugationAction S).ker by
      rw [conjugationAction_ker]; exact z.property)
  let mu : Subgroup.centralizer (S : Set A) →* cyclotomicClosureˣ := 1
  have hsR (z : Subgroup.centralizer (S : Set A)) (v : Fin X.val.realization.degree → cyclotomicClosure) :
      R (z : A) v = (mu z : cyclotomicClosure) • v := by
    rw [hc z, map_one]
    simp [mu]
  have hsL (z : Subgroup.centralizer (S : Set A)) (v : Fin 1 → cyclotomicClosure) :
      L ⟨(z : A), geo.centralizer_le z.property⟩ v = (mu z : cyclotomicClosure) • v := by
    have he : (⟨(z : A), geo.centralizer_le z.property⟩ : H) = 1 := Subtype.ext (hc z)
    rw [he, map_one]
    simp [mu]
  have returns (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
      (hfix : FixesFieldInCyclotomicClosure alpha.field sigma) :
      Nonempty (CyclotomicCommonReturn S H R L sigma) := by
    rw [hf] at hfix
    obtain ⟨ell, hX, hline⟩ := hreturns sigma hfix
    obtain ⟨T, hT⟩ := OrdinaryFixedRealizationR2.matrix_return X.val.realization hA sigma
      (ell.comp (QuotientGroup.mk' S)) (by simpa only [Irr.ofOrdinary_realization] using hX)
    refine ⟨{ returnCharacter := LinearCharacterGalois.closure ell
              upperConjugator := T
              lowerConjugator := 1
              upper_return := ?_
              lower_return := ?_ }⟩
    · intro z
      simpa only [QuotientCharacterCommonReturnR11.closure_comp, MonoidHom.comp_apply] using hT z
    · intro z
      simpa only [Units.val_one, one_mul, mul_one,
        QuotientCharacterCommonReturnR11.closure_comp, MonoidHom.comp_apply,
        Subgroup.subtype_apply] using
        CyclotomicLinearCharacter.coefficient_return Y sigma
          (ell.comp ((QuotientGroup.mk' S).comp H.subtype)) hline z
  let P := cyclotomicMatchedPairOfRepresentations S H rho.realization alpha geo R L
    hR hL mu hsR hsL returns
  exact ⟨P, hf, rfl, HEq.rfl, rfl, HEq.rfl⟩
end SameCharacters

variable (F L k : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  [Field k] [Finite k] [Algebra k L] [Algebra.IsAlgebraic k L]
  (m : ℕ) (hcard : Nat.card k = Nat.card F ^ (2 * m))
  [Algebra F k] [Algebra.IsAlgebraic F k]
  {A : Type} [Group A] [Finite A]
  (iota : GL (Fin 3) k × (shortHom (F := k)).range →* A)

/-- Construct the original pair from one upper/lower factory and actual spinor geometry. -/
theorem exists_original_matched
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
    (S D : Subgroup A) [S.Normal] [D.Normal] (hSD : S ≤ D)
    (hSL : ∀ M : SL(3, k), iota (SpecialLinearGroup.toGL M, 1) ∈ S)
    (hBD : base (coefficient F L k m hcard) (basis F L 2 (by decide)) iota d ≤ D)
    (hsplit : D.IsComplement' (Subgroup.zpowers phi))
    (horder : orderOf phi = 2 * m)
    (a r : ℕ) (hsr : 2 * m = 2 ^ a * r)
    (hr : Odd r) (rho : Irr S) (theta : Irr D)
    (hrestriction : ∀ z : S, theta (Subgroup.inclusion hSD z) = rho z)
    (hrational : theta.field = ⊥)
    (hfixed : ∀ z : D, theta (MulAut.conjNormal phi z) = theta z)
    {T : Type} (series : T → Set (Irr D))
    (hpartition : ∀ i j (chi : Irr D), chi ∈ series i → chi ∈ series j → i = j)
    (perm : A → T → T)
    (hperm : ∀ g t chi, chi ∈ series t →
      Irr.automorphism (MulAut.conjNormal g) chi ∈ series (perm g t))
    (s : T) (hocc : theta ∈ series s)
    (Fbasis : IntermediateField ℚ ℂ) [NumberField Fbasis]
    (hA : BrauerRealisationInput A) (hD : BrauerRealisationInput D)
    (hMiddle : BrauerRealisationInput (overgroup D phi (2 ^ a)))
    (residue : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hpublished : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ p →
      letI : Fact ell.Prime := ⟨hell⟩
      (residue ell hell).SerreLatticeIndependenceInput ∧
        (residue ell hell).NavarroStableTraceInput D)
    (hCE : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ p →
      letI : Fact ell.Prime := ⟨hell⟩
      CEBasis D (residue ell hell) Fbasis (series s))
    (hiotaD : ∀ v, iota v ∈ D)
    (spinor : D →* OddOrthogonalSpinorTorusR34.SquareClasses k)
    (hspin : ∀ g : GL (Fin 3) k,
      spinor ⟨iota (g, 1), hiotaD _⟩ =
        QuotientGroup.mk' (Squares (k := k)) (GeneralLinearGroup.det g))
    (hkernel : spinor.ker = S.subgroupOf D)
    (hnoncomm : ¬ IsMulCommutative S)
    (hfaithful : Function.Injective (conjugationAction S)) :
    ∃ X : CharacterExtensions S rho, ∃ j : Fin (2 ^ a), ∃ x : kˣ,
      let h := ambientTorus F L k m hcard iota (x, 1) * phi
      let f := coefficient F L k m hcard
      let b := basis F L 2 (by decide)
      ∃ Y : carrier (base f b iota d) h →* ℂˣ,
      ∃ P : CyclotomicMatchedPairData S (carrier (base f b iota d) h)
        rho.realization (conjugationImage S),
        (∀ z : D, X (z : A) = theta z) ∧
        X.val.field ≤ cyclotomicField (8 * 2 ^ a * p) ∧
        h * phi⁻¹ ∈ S ∧
        S ⊓ carrier (base f b iota d) h = (lowerMap f b iota d).range ∧
        Y (generator (base f b iota d) h) = complexRoot (8 * 2 ^ a) ^ (j : ℕ) ∧
        P.alpha.field = cyclotomicField (8 * p) ∧
        P.upperDimension = X.val.realization.degree ∧
        HEq P.upper (hA.realise X.val.realization).representation ∧
        P.lowerDimension = 1 ∧
        HEq P.lower (CyclotomicLinearCharacter.representation Y) := by
  classical
  obtain ⟨X, htheta, _, hX, j, x, hcoset, _, _, hHD, beta, hbeta, Y, hY, hy, _, hreturns⟩ :=
    HigherBSingletonOriginalUpperReturnsR55.exists_original_upper_lower_return
      F L k m hcard iota hiota d hd8 p hp hodd phi hfield hroot
      S D hSD hSL hBD hsplit horder a r hsr hr rho theta hrestriction
      hrational hfixed series hpartition perm hperm s hocc Fbasis hA hD hMiddle
      residue hpublished hCE
  let f := coefficient F L k m hcard
  let b := basis F L 2 (by decide)
  let h := ambientTorus F L k m hcard iota (x, 1) * phi
  let H := carrier (base f b iota d) h
  obtain ⟨hI, geo⟩ := geometry_from_spinor f b iota d p hodd S D H hSD
    hiotaD spinor hspin hkernel phi h hsplit hHD (generator_mem _ _)
    hcoset hnoncomm hfaithful
  obtain ⟨P, hf, hr, hR, hl, hL⟩ := pair_from_same_characters S H
    (lowerMap f b iota d).range hI geo hfaithful rho X hA beta Y
    (fun z => hY z) (cyclotomicField (8 * p)) hbeta hreturns
  exact ⟨X, j, x, Y, P, htheta, hX, hcoset, hI, hy, hf, hr, hR, hl, hL⟩
end Feit.HigherBSingletonOriginalMatchedR55
