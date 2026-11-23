import Feit.CyclotomicResidueRootsR12
import Feit.OrdinaryCharacterIntegralValues
import Feit.CyclotomicClosure

/-! The original ordinary-character value is constructed as the sum of its
actual integral eigenroots. Coefficient residue congruence and twist
vanishing are therefore consequences of the root action, not new inputs. -/
noncomputable section
namespace Feit.CyclotomicCharacterResidueR12

abbrev Integers := integralClosure ℤ cyclotomicClosure

def complexMap : Integers →+* ℂ :=
  cyclotomicClosure.subtype.comp
    (integralClosure ℤ cyclotomicClosure).val.toRingHom

def root (n : ℕ) (hn : 0 < n) (z : cyclotomicClosure) (hz : z ^ n = 1) : Integers :=
  ⟨z, by
    apply IsIntegral.of_pow (n := n) hn
    rw [hz]
    exact isIntegral_one⟩

theorem root_pow (n : ℕ) (hn : 0 < n) (z : cyclotomicClosure) (hz : z ^ n = 1) :
    root n hn z hz ^ n = 1 := Subtype.ext hz

def coefficient (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) : Integers →+* Integers :=
  (σ.restrictScalars ℤ).toAlgHom.mapIntegralClosure.toRingHom

variable {G : Type*} [Group G] [Finite G]

def eigenRoots (χ : OrdinaryIrreducibleCharacter G) (g : G) : Multiset Integers :=
  (χ.representation g).charpoly.roots.attach.map fun z =>
    let hn := Nat.pos_of_ne_zero (Monoid.exponent_ne_zero_of_finite (G := G))
    let hz := χ.charpoly_root_pow_exponent g
      ((Polynomial.mem_roots (χ.representation g).charpoly_monic.ne_zero).mp z.property)
    root (Monoid.exponent G) hn
      ⟨z.val, cyclotomicField_le_closure hn (mem_cyclotomicField_of_pow_eq_one hz)⟩
      (Subtype.ext hz)

theorem eigenRoots_pow (χ : OrdinaryIrreducibleCharacter G) (g : G) :
    ∀ z ∈ eigenRoots χ g, z ^ Monoid.exponent G = 1 := by
  intro z hz
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hz
  exact root_pow _ _ _ _

def value (χ : OrdinaryIrreducibleCharacter G) (g : G) : Integers :=
  (eigenRoots χ g).sum

theorem value_complex (χ : OrdinaryIrreducibleCharacter G) (g : G) :
    complexMap (value χ g) = χ.character g := by
  unfold value
  rw [map_multiset_sum]
  unfold eigenRoots
  rw [Multiset.map_map]
  change ((χ.representation g).charpoly.roots.attach.map Subtype.val).sum = _
  rw [Multiset.attach_map_val]
  exact (Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)).symm

theorem field_le_closure (χ : OrdinaryIrreducibleCharacter G) :
    χ.field ≤ cyclotomicClosure :=
  χ.field_le_cyclotomic_exponent.trans
    (cyclotomicField_le_closure (Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite))

theorem value_coe (χ : OrdinaryIrreducibleCharacter G) (g : G) :
    (value χ g : cyclotomicClosure) = characterInField χ.character (field_le_closure χ) g :=
  Subtype.ext (value_complex χ g)

variable {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
  (f : Integers →+* k) (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)

theorem value_residue_eq
    (hfix : ∀ (m : ℕ), p.Coprime m → ∀ z : cyclotomicClosure, z ^ m = 1 → σ z = z)
    (χ : OrdinaryIrreducibleCharacter G) (g : G) :
    f (coefficient σ (value χ g)) = f (value χ g) := by
  apply CyclotomicResidueRootsR12.sum_roots_residue_eq p f (coefficient σ) _
    (Monoid.exponent_ne_zero_of_finite (G := G)) (eigenRoots χ g) (eigenRoots_pow χ g)
  intro m hm z hz
  apply Subtype.ext
  exact hfix m hm z.val (congrArg (fun x : Integers => x.val) hz)

theorem value_residue_zero
    (hfix : ∀ (m : ℕ), p.Coprime m → ∀ z : cyclotomicClosure, z ^ m = 1 → σ z = z)
    (χ : OrdinaryIrreducibleCharacter G) (g : G)
    {m : ℕ} (hm : 0 < m) (ω : cyclotomicClosure) (hω : ω ^ m = 1)
    (hregular : ω ^ (p ^ m.factorization p) ≠ 1)
    (htwist : σ (characterInField χ.character (field_le_closure χ) g) =
      ω * characterInField χ.character (field_le_closure χ) g) :
    f (value χ g) = 0 := by
  have hroot : root m hm ω hω ^ (p ^ m.factorization p) ≠ 1 := by
    intro h
    exact hregular (congrArg (fun x : Integers => x.val) h)
  have hne := CyclotomicResidueRootsR12.root_residue_ne_one p f hm.ne'
    (root_pow m hm ω hω) hroot
  have ht : coefficient σ (value χ g) = root m hm ω hω * value χ g := by
    apply Subtype.ext
    change σ (value χ g : cyclotomicClosure) = ω * (value χ g : cyclotomicClosure)
    simpa only [value_coe] using htwist
  have he : f (root m hm ω hω) * f (value χ g) = f (value χ g) := by
    simpa only [ht, map_mul] using value_residue_eq p f σ hfix χ g
  have hz : (f (root m hm ω hω) - 1) * f (value χ g) = 0 := by
    rw [sub_mul, one_mul, he, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)

end Feit.CyclotomicCharacterResidueR12
