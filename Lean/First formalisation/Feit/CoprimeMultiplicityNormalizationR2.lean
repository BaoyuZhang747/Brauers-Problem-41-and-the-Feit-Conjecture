import Feit.CoprimeMultiplicityExtensionR2
import Feit.VirtualMultiplicityTwist
import Feit.CyclicIrreducibleExtension
import Feit.VirtualMultiplicityLine
import Feit.VirtualDeterminantGalois

/-!+# Determinant normalization with the prescribed target representation fixed

For `fin:coprime-multiplicity`, the actual normal Hom representation supplies
the determinant line. A coprime root of this quotient line twists only the
lower extension, making the actual Hom determinant one. The ordinary adapter
uses the literal character inner product and derives conjugate equivalences
from character invariance. No matched pair or extension is an input there.
-/

noncomputable section
open Feit.VirtualMultiplicity
namespace Feit.CoprimeMultiplicityNormalizationR2

section Determinants
variable {K G V W : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem determinantLine_equiv {R : Representation K G V} {S : Representation K G W}
    (e : Representation.Equiv R S) : determinantLine R = determinantLine S := by
  ext g
  change LinearMap.det (R g) = LinearMap.det (S g)
  exact determinant_eq_of_representationEquiv e g

theorem determinantLine_scalarTwist (R : Representation K G V) (a : G →* Kˣ) :
    determinantLine (WreathTensor.scalarTwist a R) = a ^ Module.finrank K V * determinantLine R := by
  ext g
  change LinearMap.det ((a g : K) • R g) =
    (a g : K) ^ Module.finrank K V * LinearMap.det (R g)
  exact LinearMap.det_smul _ _

end Determinants

section Lines
variable {K Q : Type*} [Field K] [Group Q] [Finite Q]

omit [Finite Q] in
theorem line_pow_card (d : Q →* Kˣ) : d ^ Nat.card Q = 1 := by
  ext q
  simp only [MonoidHom.pow_apply, MonoidHom.one_apply, ← map_pow, pow_card_eq_one', map_one]

omit [Finite Q] in
/-- The coprime root stays an actual quotient character. -/
theorem exists_line_pow_eq (m : ℕ) (hm : m.Coprime (Nat.card Q)) (d : Q →* Kˣ) :
    ∃ a : Q →* Kˣ, a ^ m = d := by
  refine ⟨d ^ Nat.gcdA m (Nat.card Q), ?_⟩
  have he : (1 : ℤ) = (m : ℤ) * Nat.gcdA m (Nat.card Q) +
      (Nat.card Q : ℤ) * Nat.gcdB m (Nat.card Q) := by
    simpa only [hm, Nat.cast_one] using Nat.gcd_eq_gcd_ab m (Nat.card Q)
  apply MonoidHom.ext
  intro q
  change (d q ^ Nat.gcdA m (Nat.card Q)) ^ m = d q
  have hd : d q ^ Nat.card Q = 1 := by rw [← map_pow, pow_card_eq_one', map_one]
  calc
    (d q ^ Nat.gcdA m (Nat.card Q)) ^ m = d q ^ ((m : ℤ) * Nat.gcdA m (Nat.card Q)) := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm]
    _ = d q ^ ((m : ℤ) * Nat.gcdA m (Nat.card Q) +
        (Nat.card Q : ℤ) * Nat.gcdB m (Nat.card Q)) := by
      rw [zpow_add, zpow_mul (d q) (Nat.card Q : ℤ), zpow_natCast, hd, one_zpow, mul_one]
    _ = d q := by rw [← he, zpow_one]

end Lines

section Multiplicity
open VirtualMultiplicity
variable {K G V W : Type*} [Field K] [Group G] [Finite G]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  (N : Subgroup G) [N.Normal]
  (Y : Representation K G V) (R : Representation K G W)

omit [Finite G] in
/-- Twisting the lower extension contributes the inverse dimension power
to the determinant of the genuine quotient Hom representation. -/
theorem determinantLine_twistExtension (a : G ⧸ N →* Kˣ) :
    determinantLine (representation N (twistExtension N Y a) R) =
      (a⁻¹) ^ Module.finrank K (Space N Y R) * determinantLine (representation N Y R) := by
  rw [determinantLine_equiv (twistRepresentationEquiv N Y R a), determinantLine_scalarTwist]

omit [Finite G] in
/-- A determinant-one lower twist is constructed, retaining the prescribed
target representation and the exact lower normal restriction. -/
theorem exists_normalized_twist
    (hm : (Module.finrank K (Space N Y R)).Coprime (Nat.card (G ⧸ N))) :
    ∃ Z : Representation K G V,
      Z.comp N.subtype = Y.comp N.subtype ∧
      determinantLine (representation N Z R) = 1 := by
  obtain ⟨a, ha⟩ := exists_line_pow_eq _ hm (determinantLine (representation N Y R))
  refine ⟨twistExtension N Y a, ?_, ?_⟩
  · ext n v
    change (a (QuotientGroup.mk' N (n : G)) : K) • Y n v = Y n v
    have hn : QuotientGroup.mk' N (n : G) = 1 :=
      (QuotientGroup.eq_one_iff (n : G)).mpr n.property
    rw [hn, map_one, Units.val_one, one_smul]
  · rw [determinantLine_twistExtension]
    apply MonoidHom.ext
    intro q
    change (a q)⁻¹ ^ Module.finrank K (Space N Y R) * determinantLine (representation N Y R) q = 1
    rw [inv_pow, show a q ^ Module.finrank K (Space N Y R) =
      determinantLine (representation N Y R) q from DFunLike.congr_fun ha q, inv_mul_cancel]

end Multiplicity

section Ordinary
variable {G W : Type*} [Group G] [Finite G]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  (M : Subgroup G) [M.Normal] (ψ : OrdinaryIrreducibleCharacter M)
  (R : Representation ℂ G W)

/-- Literal ordinary character invariance and the actual restriction pairing
construct an irreducible lower extension with determinant-one multiplicity.
The ambient representation `R` is the same one in the input and conclusion. -/
theorem exists_ordinary_normalized_extension (p m : ℕ)
    (hQ : IsPGroup p (G ⧸ M)) (hm : m.Coprime p)
    (hinv : ∀ g : G, ∀ x : M, ψ.character (conjugationAction M g x) = ψ.character x)
    (hmult : characterInnerProduct ψ.character (Representation.character (R.comp M.subtype)) = (m : ℂ)) :
    ∃ Y : Representation ℂ G (Fin ψ.dimension → ℂ),
      Y.comp M.subtype = ψ.representation ∧ Representation.IsIrreducible Y ∧
      Module.finrank ℂ (VirtualMultiplicity.Space M Y R) = m ∧
      determinantLine (VirtualMultiplicity.representation M Y R) = 1 := by
  let : Representation.IsIrreducible ψ.representation := ψ.irreducible
  let : Nonempty (Fin ψ.dimension) := ⟨⟨0, ψ.degree_pos⟩⟩
  have hi : ∀ g : G, Nonempty (Representation.Equiv ψ.representation
      (ψ.representation.comp (conjugationAction M g).toMonoidHom)) := by
    intro g
    apply nonempty_representationEquiv_of_character_eq_of_irreducible_left
    funext x
    exact (hinv g x).symm
  have hdim : Module.finrank ℂ
      (CliffordHom.Extension.Multiplicity (ρ := ψ.representation) R) = m := by
    change characterInnerProduct ψ.representation.character
      (Representation.character (R.comp M.subtype)) = (m : ℂ) at hmult
    rw [characterInnerProduct_eq_finrank] at hmult
    exact_mod_cast hmult
  obtain ⟨Y, hY⟩ := CoprimeMultiplicityExtensionR2.exists_extension_of_pGroup_coprime_multiplicity
    M ψ.representation hi R p hQ (by simpa only [hdim] using hm)
  have hdY : Module.finrank ℂ (VirtualMultiplicity.Space M Y R) = m := by
    change Module.finrank ℂ
      (Representation.IntertwiningMap (Y.comp M.subtype) (R.comp M.subtype)) = m
    rw [hY]
    exact hdim
  obtain ⟨k, hk⟩ := hQ.exists_card_dvd_pow
  have hcop : m.Coprime (Nat.card (G ⧸ M)) := (hm.pow_right k).of_dvd_right hk
  obtain ⟨Z, hZ, hdet⟩ := exists_normalized_twist M Y R (by rwa [hdY])
  have hrest : Z.comp M.subtype = ψ.representation := hZ.trans hY
  let : Representation.IsIrreducible (Z.comp M.subtype) := hrest ▸ ψ.irreducible
  refine ⟨Z, hrest, CyclicIrreducibleExtension.irreducible_of_restriction M Z, ?_, hdet⟩
  change Module.finrank ℂ
    (Representation.IntertwiningMap (Z.comp M.subtype) (R.comp M.subtype)) = m
  rw [hrest]
  exact hdim

end Ordinary
end Feit.CoprimeMultiplicityNormalizationR2
