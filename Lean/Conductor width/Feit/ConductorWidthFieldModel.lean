import Feit.ConductorWidthFieldOrbit
import Feit.CyclotomicGalois

/-! Original cyclotomic coordinates for the period-field character example:
the cyclic group consists of the actual roots of unity, and the acting
subgroup consists of actual rational Galois automorphisms. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ConductorWidth.FieldModel

variable (c : ℕ) [NeZero c]
abbrev Ambient := cyclotomicField c
abbrev Galois := Ambient c ≃ₐ[ℚ] Ambient c
abbrev Cyclic := rootsOfUnity c (Ambient c)

def zeta : Ambient c := IsCyclotomicExtension.zeta c ℚ (Ambient c)
theorem zeta_primitive : IsPrimitiveRoot (zeta c) c :=
  IsCyclotomicExtension.zeta_spec c ℚ (Ambient c)

def generator : Cyclic c := rootsOfUnity.mkOfPowEq (zeta c) (zeta_primitive c).pow_eq_one

theorem cyclic_card : Nat.card (Cyclic c) = c := (zeta_primitive c).card_rootsOfUnity

variable (H : Subgroup (Galois c))

def action : H →* MulAut (Cyclic c) where
  toFun σ := σ.val.toRingEquiv.toMulEquiv.restrictRootsOfUnity c
  map_one' := by
    apply MulEquiv.ext
    intro z
    apply rootsOfUnity.coe_injective
    rfl
  map_mul' σ τ := by
    apply MulEquiv.ext
    intro z
    apply rootsOfUnity.coe_injective
    rfl

@[simp] theorem action_value (σ : H) (z : Cyclic c) :
    ((action c H σ z).val : Ambient c) = σ.val (z.val : Ambient c) := rfl

abbrev Group := Cyclic c ⋊[action c H] H

instance groupFinite : Finite (Group c H) :=
  Finite.of_equiv (Cyclic c × H) SemidirectProduct.equivProd.symm

def line : Cyclic c →* ℂˣ :=
  (Units.map (Ambient c).subtype.toMonoidHom).comp (rootsOfUnity c (Ambient c)).subtype

@[simp] theorem line_value (z : Cyclic c) :
    (line c z : ℂ) = ((z.val : Ambient c) : ℂ) := rfl

theorem line_faithful : Function.Injective (line c) := by
  intro z w he
  apply rootsOfUnity.coe_injective
  apply Subtype.val_injective
  exact congrArg Units.val he

theorem separated (σ τ : H) (hne : σ ≠ τ) :
    ∃ z : Cyclic c, line c (action c H σ z) ≠ line c (action c H τ z) := by
  refine ⟨generator c, ?_⟩
  intro he
  apply hne
  apply Subtype.ext
  apply IsCyclotomicExtension.algEquiv_eq_of_apply_eq {c} ℚ (Ambient c)
  intro n hn hn0
  have hnc : n = c := Set.mem_singleton_iff.mp hn
  subst n
  refine ⟨zeta c, zeta_primitive c, ?_⟩
  apply Subtype.val_injective
  exact congrArg Units.val he

local instance galoisFintype : Fintype (Galois c) := Fintype.ofFinite _
local instance subgroupFintype : Fintype H := Fintype.ofFinite _

def representation : Representation ℂ (Group c H) (H → ℂ) :=
  FieldOrbit.representation (action c H) (line c)

theorem representation_irreducible : Representation.IsIrreducible (representation c H) :=
  FieldOrbit.irreducible (action c H) (line c) (separated c H)

def ordinary : OrdinaryIrreducibleCharacter (Group c H) :=
  OrdinaryIrreducibleCharacter.ofRepresentation (representation c H) (representation_irreducible c H)

@[simp] theorem ordinary_character : (ordinary c H).character = (representation c H).character :=
  OrdinaryIrreducibleCharacter.ofRepresentation_character _ _

def period (x : Ambient c) : Ambient c := ∑ σ : H, σ.val x

theorem character_inl (z : Cyclic c) :
    (ordinary c H).character (SemidirectProduct.inl z) =
      (period c H (z.val : Ambient c) : ℂ) := by
  rw [ordinary_character]
  change (FieldOrbit.representation (action c H) (line c)).character _ = _
  rw [FieldOrbit.character_inl]
  simp only [line_value, action_value, period, IntermediateField.coe_sum]

theorem character_generator :
    (ordinary c H).character (SemidirectProduct.inl (generator c)) =
      (period c H (zeta c) : ℂ) := character_inl c H (generator c)

theorem character_off_cyclic (g : Group c H) (hg : g.right ≠ 1) :
    (ordinary c H).character g = 0 := by
  rw [ordinary_character]
  exact (FieldOrbit.character_formula (action c H) (line c) g).trans (if_neg hg)

end Feit.ConductorWidth.FieldModel
