import Feit.CyclicComplexPairingR3
import Feit.ScalarTorusNormDivisorTowerR3

/-! Genuine divisor-level torus pairings, using one common-level generator
and one faithful complex character. The smaller generator is its actual
norm and the smaller faithful character is its literal restriction.
Norm inflation is adjoint to the actual subgroup inclusion. -/

noncomputable section
namespace Feit.DivisorTorusPairingR4
open FiniteTorusCharacterFourierR3 ScalarTorusNormDivisorsR3
open ScalarTorusNormDivisorTowerR3 ScalarTorusGeneratorsR3 CyclicComplexPairingR3

variable {T : Type*} [CommGroup T]

def inclusion (φ : MulAut T) (d M : ℕ) (hdiv : d ∣ M) :
    fixedTorus φ d →* fixedTorus φ M where
  toFun x := ⟨x.val, x.property.trans_dvd hdiv⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem inclusion_val (φ : MulAut T) (d M : ℕ) (hdiv : d ∣ M)
    (x : fixedTorus φ d) : (inclusion φ d M hdiv x).val = x.val := rfl

theorem inclusion_injective (φ : MulAut T) (d M : ℕ) (hdiv : d ∣ M) :
    Function.Injective (inclusion φ d M hdiv) := by
  intro x y h
  exact Subtype.ext (congrArg (fun z : fixedTorus φ M => z.val) h)

theorem inclusion_tower (φ : MulAut T) (d m M : ℕ) (hdm : d ∣ m) (hmM : m ∣ M) :
    (inclusion φ m M hmM).comp (inclusion φ d m hdm) =
      inclusion φ d M (dvd_trans hdm hmM) := by
  ext x
  rfl

variable (φ : MulAut T) (M d : ℕ) (hdiv : d ∣ M)
  (g : fixedTorus φ M) (hg : ∀ x, x ∈ Subgroup.zpowers g)
  (β : fixedTorus φ M →* ℂˣ)

def levelGenerator : fixedTorus φ d := normTo φ M d hdiv g

include hg in
theorem levelGenerator_generates (hnorm : Function.Surjective (normTo φ M d hdiv)) :
    ∀ x, x ∈ Subgroup.zpowers (levelGenerator φ M d hdiv g) :=
  generates_image _ hnorm g hg

def levelCharacter : fixedTorus φ d →* ℂˣ := β.comp (inclusion φ d M hdiv)

@[simp] theorem levelCharacter_apply (x : fixedTorus φ d) :
    levelCharacter φ M d hdiv β x = β (inclusion φ d M hdiv x) := rfl

theorem levelCharacter_injective (hβ : Function.Injective β) :
    Function.Injective (levelCharacter φ M d hdiv β) :=
  hβ.comp (inclusion_injective φ d M hdiv)

def levelPairingHom (hnorm : Function.Surjective (normTo φ M d hdiv)) :
    fixedTorus φ d →* (fixedTorus φ d →* ℂˣ) :=
  pairingHom (levelGenerator φ M d hdiv g)
    (levelGenerator_generates φ M d hdiv g hg hnorm) (levelCharacter φ M d hdiv β)

@[simp] theorem levelPairingHom_generator
    (hnorm : Function.Surjective (normTo φ M d hdiv)) (a : fixedTorus φ d) :
    levelPairingHom φ M d hdiv g hg β hnorm a (normTo φ M d hdiv g) =
      β (inclusion φ d M hdiv a) :=
  character_generator (levelGenerator φ M d hdiv g)
    (levelGenerator_generates φ M d hdiv g hg hnorm) (levelCharacter φ M d hdiv β) a

variable [Finite (fixedTorus φ M)]

def levelPairingEquiv (hnorm : Function.Surjective (normTo φ M d hdiv))
    (hβ : Function.Injective β) : fixedTorus φ d ≃* (fixedTorus φ d →* ℂˣ) := by
  letI : Finite (fixedTorus φ d) := Finite.of_injective _ (inclusion_injective φ d M hdiv)
  exact pairingEquiv (levelGenerator φ M d hdiv g)
    (levelGenerator_generates φ M d hdiv g hg hnorm) (levelCharacter φ M d hdiv β)
    (levelCharacter_injective φ M d hdiv β hβ)

@[simp] theorem levelPairingEquiv_apply
    (hnorm : Function.Surjective (normTo φ M d hdiv)) (hβ : Function.Injective β)
    (a x : fixedTorus φ d) :
    levelPairingEquiv φ M d hdiv g hg β hnorm hβ a x =
      levelPairingHom φ M d hdiv g hg β hnorm a x := rfl

omit [Finite (fixedTorus φ M)] in
theorem pairing_norm_inclusion (hnorm : Function.Surjective (normTo φ M d hdiv))
    (a : fixedTorus φ d) :
    pairingHom g hg β (inclusion φ d M hdiv a) =
      (levelPairingHom φ M d hdiv g hg β hnorm a).comp (normTo φ M d hdiv) := by
  apply (MonoidHom.eq_iff_eq_on_generator hg _ _).mpr
  change character g hg β (inclusion φ d M hdiv a) g =
    levelPairingHom φ M d hdiv g hg β hnorm a (normTo φ M d hdiv g)
  rw [character_generator, levelPairingHom_generator]

omit [Finite (fixedTorus φ M)] in
theorem levelGenerator_norm (m : ℕ) (hd : 0 < d) (hm : 0 < m)
    (hdm : d ∣ m) (hmM : m ∣ M) :
    normTo φ m d hdm (levelGenerator φ M m hmM g) =
      levelGenerator φ M d (dvd_trans hdm hmM) g :=
  DFunLike.congr_fun (normTo_tower φ M m d hd hm hdm hmM) g

omit [Finite (fixedTorus φ M)] in
theorem level_pairing_norm_inclusion (m : ℕ) (hd : 0 < d) (hm : 0 < m)
    (hdm : d ∣ m) (hmM : m ∣ M)
    (hnormm : Function.Surjective (normTo φ M m hmM))
    (hnormd : Function.Surjective (normTo φ M d (dvd_trans hdm hmM)))
    (a : fixedTorus φ d) :
    levelPairingHom φ M m hmM g hg β hnormm (inclusion φ d m hdm a) =
      (levelPairingHom φ M d (dvd_trans hdm hmM) g hg β hnormd a).comp
        (normTo φ m d hdm) := by
  apply (MonoidHom.eq_iff_eq_on_generator
    (levelGenerator_generates φ M m hmM g hg hnormm) _ _).mpr
  change levelPairingHom φ M m hmM g hg β hnormm (inclusion φ d m hdm a)
      (normTo φ M m hmM g) =
    levelPairingHom φ M d (dvd_trans hdm hmM) g hg β hnormd a
      (normTo φ m d hdm (levelGenerator φ M m hmM g))
  rw [levelPairingHom_generator, levelGenerator_norm φ M d g m hd hm hdm hmM]
  dsimp only [levelGenerator]
  rw [levelPairingHom_generator]
  rfl

end Feit.DivisorTorusPairingR4
