import Feit.LadischChiefGeometry
import Feit.LadischConstituents
import Feit.PrimitiveCentralCharacter
import Feit.OuterActions

/-!
# The actual irreducible character on the derived chief group

For literal Ladisch replacement data, restrict the prescribed character on
K = L ∩ V to the actual embedded derived group N. The proved K = NC and
Z(K) = C geometry gives irreducibility. The genuine nu constituent forces
the central scalars and their faithfulness. The same original multiplicity
in xi|K yields xi|N and V-invariance, without any multiplicity-one premise.
-/

noncomputable section
namespace Feit.LadischReplacement.Data

variable {G A : Type} [Group G] [Finite G] [Group A] [Finite A]
  {Z₀ : Subgroup G} [Z₀.Normal] {η₀ : OrdinaryIrreducibleCharacter Z₀}
  {Z : Subgroup A} [Z.Normal] {η : OrdinaryIrreducibleCharacter Z}
  (D : Data Z₀ η₀ Z η) (L : Subgroup A) [L.Normal]

attribute [local instance] normal_V

theorem chiefDerived_le_chiefGroup : D.chiefDerived L ≤ D.chiefGroup L :=
  ReplacementChiefGeometry.derived_le D.V L

theorem chiefDerived_le_V : D.chiefDerived L ≤ D.V :=
  (D.chiefDerived_le_chiefGroup L).trans inf_le_right

def derivedInsideChief : Subgroup (D.chiefGroup L) :=
  (D.chiefDerived L).subgroupOf (D.chiefGroup L)

def centralInsideChief : Subgroup (D.chiefGroup L) :=
  D.C.subgroupOf (D.chiefGroup L)

def derivedInsideChiefEquiv : D.derivedInsideChief L ≃* D.chiefDerived L :=
  Subgroup.subgroupOfEquivOfLe (D.chiefDerived_le_chiefGroup L)

def centralInsideChiefEquiv (hZL : Z ≤ L) : D.centralInsideChief L ≃* D.C :=
  Subgroup.subgroupOfEquivOfLe (D.C_le_chiefGroup L hZL)

def nuInsideChief (hZL : Z ≤ L) : OrdinaryIrreducibleCharacter (D.centralInsideChief L) :=
  D.nu.pullbackOfEquiv (D.centralInsideChiefEquiv L hZL)

omit [L.Normal] in
theorem nuInsideChief_faithful (hZL : Z ≤ L) :
    Function.Injective (D.nuInsideChief L hZL).representation :=
  D.nu_faithful.comp (D.centralInsideChiefEquiv L hZL).injective

omit [L.Normal] in
theorem nuInsideChief_above (hZL : Z ≤ L)
    (τ : OrdinaryIrreducibleCharacter (D.chiefGroup L))
    (hAbove : ∃ f : Representation.IntertwiningMap D.nu.representation
      (τ.representation.comp (Subgroup.inclusion (D.C_le_chiefGroup L hZL))), f ≠ 0) :
    ∃ f : Representation.IntertwiningMap (D.nuInsideChief L hZL).representation
      (τ.representation.comp (D.centralInsideChief L).subtype), f ≠ 0 :=
  (nonzero_intertwiner_comp_iff_of_surjective D.nu.representation
    (τ.representation.comp (Subgroup.inclusion (D.C_le_chiefGroup L hZL)))
    (D.centralInsideChiefEquiv L hZL).toMonoidHom
    (D.centralInsideChiefEquiv L hZL).surjective).mpr hAbove

variable (hZL : Z ≤ L) [Group.IsPerfect (L ⧸ Z.subgroupOf L)]
  (hcenter : Subgroup.center (L ⧸ Z.subgroupOf L) = ⊥)

include hZL hcenter in
omit [Group.IsPerfect (L ⧸ Z.subgroupOf L)] in
theorem centralInsideChief_eq_center :
    D.centralInsideChief L = Subgroup.center (D.chiefGroup L) :=
  (D.chief_center_eq L hZL hcenter).symm

include hZL in
theorem factorInsideChief :
    ∀ k : D.chiefGroup L, ∃ n : D.derivedInsideChief L,
      ∃ c : D.centralInsideChief L, k = (n : D.chiefGroup L) * (c : D.chiefGroup L) := by
  intro k
  obtain ⟨n, c, he⟩ := D.chief_factor L hZL k
  exact ⟨(D.derivedInsideChiefEquiv L).symm n,
    (D.centralInsideChiefEquiv L hZL).symm c, Subtype.ext he⟩

/-- Restriction in the subgroup-of-K presentation, with irreducibility proved
by the actual central-product invariant-subspace equivalence. -/
def derivedCharacterInsideChief (τ : OrdinaryIrreducibleCharacter (D.chiefGroup L)) :
    OrdinaryIrreducibleCharacter (D.derivedInsideChief L) :=
  CentralProductRestriction.character (D.derivedInsideChief L) (D.centralInsideChief L)
    (D.factorInsideChief L hZL) (le_of_eq (D.centralInsideChief_eq_center L hZL hcenter)) τ

/-- The irreducible character on the actual embedded N, retaining the original
coordinate representation and its literal restriction. -/
def derivedCharacter (τ : OrdinaryIrreducibleCharacter (D.chiefGroup L)) :
    OrdinaryIrreducibleCharacter (D.chiefDerived L) :=
  (D.derivedCharacterInsideChief L hZL hcenter τ).pullbackOfEquiv
    (D.derivedInsideChiefEquiv L).symm

@[simp] theorem derivedCharacter_character
    (τ : OrdinaryIrreducibleCharacter (D.chiefGroup L)) (n : D.chiefDerived L) :
    (D.derivedCharacter L hZL hcenter τ).character n =
      τ.character (Subgroup.inclusion (D.chiefDerived_le_chiefGroup L) n) := rfl

@[simp] theorem derivedCharacter_degree
    (τ : OrdinaryIrreducibleCharacter (D.chiefGroup L)) :
    (D.derivedCharacter L hZL hcenter τ).degree = τ.degree := rfl

/-- Literal inclusion of the actual derived group's center into the given C. -/
def chiefDerivedCenterToC (hZL : Z ≤ L)
    (hcenter : Subgroup.center (L ⧸ Z.subgroupOf L) = ⊥) :
    Subgroup.center (D.chiefDerived L) →* D.C where
  toFun z := ⟨(z.val : A), by
    exact (le_of_eq (D.chiefDerived_center_eq L hZL hcenter)) z.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The scalar of the restricted representation is exactly nu on that center. -/
theorem derivedCharacter_center_scalar
    (τ : OrdinaryIrreducibleCharacter (D.chiefGroup L))
    (hAbove : ∃ f : Representation.IntertwiningMap D.nu.representation
      (τ.representation.comp (Subgroup.inclusion (D.C_le_chiefGroup L hZL))), f ≠ 0)
    (z : Subgroup.center (D.chiefDerived L)) :
    ((D.derivedCharacter L hZL hcenter τ).centralCharacter z : ℂ) =
      D.nu.character (D.chiefDerivedCenterToC L hZL hcenter z) := by
  have hs : (D.derivedCharacter L hZL hcenter τ).representation z =
      D.nu.character (D.chiefDerivedCenterToC L hZL hcenter z) •
        (1 : Module.End ℂ (Fin τ.dimension → ℂ)) :=
    PrimitiveCentralCharacter.representation_scalar
      (D.centralInsideChief L) (le_of_eq (D.centralInsideChief_eq_center L hZL hcenter))
      τ (D.nuInsideChief L hZL) (D.nuInsideChief_above L hZL τ hAbove)
      ((D.centralInsideChiefEquiv L hZL).symm (D.chiefDerivedCenterToC L hZL hcenter z))
  have he := ((D.derivedCharacter L hZL hcenter τ).representation_center z).symm.trans hs
  have hv := congrArg (fun M : Module.End ℂ (Fin τ.dimension → ℂ) =>
    M (fun _ => 1) ⟨0, τ.degree_pos⟩) he
  change ((D.derivedCharacter L hZL hcenter τ).centralCharacter z : ℂ) * 1 =
    D.nu.character (D.chiefDerivedCenterToC L hZL hcenter z) * 1 at hv
  simpa using hv

/-- Equality of the actual unit-valued central character with the faithful
linear character nu restricted through the literal center inclusion. -/
theorem derivedCharacter_centralCharacter
    (τ : OrdinaryIrreducibleCharacter (D.chiefGroup L))
    (hAbove : ∃ f : Representation.IntertwiningMap D.nu.representation
      (τ.representation.comp (Subgroup.inclusion (D.C_le_chiefGroup L hZL))), f ≠ 0) :
    (D.derivedCharacter L hZL hcenter τ).centralCharacter =
      D.nu.determinantCharacter.comp (D.chiefDerivedCenterToC L hZL hcenter) := by
  ext z
  exact (D.derivedCharacter_center_scalar L hZL hcenter τ hAbove z).trans
    (D.nu.character_eq_determinant_of_degree_one D.nu_linear _)

theorem derivedCharacter_centralCharacter_injective
    (τ : OrdinaryIrreducibleCharacter (D.chiefGroup L))
    (hAbove : ∃ f : Representation.IntertwiningMap D.nu.representation
      (τ.representation.comp (Subgroup.inclusion (D.C_le_chiefGroup L hZL))), f ≠ 0) :
    Function.Injective (D.derivedCharacter L hZL hcenter τ).centralCharacter := by
  have hi := PrimitiveCentralCharacter.restriction_centralCharacter_injective
    (C := D.centralInsideChief L)
    (hcentral := le_of_eq (D.centralInsideChief_eq_center L hZL hcenter))
    (N := D.derivedInsideChief L) (factor := D.factorInsideChief L hZL)
    (hcenter := le_of_eq (D.centralInsideChief_eq_center L hZL hcenter).symm)
    τ (D.nuInsideChief L hZL) (D.nuInsideChief_above L hZL τ hAbove)
    (D.nuInsideChief_faithful L hZL)
  intro z w he
  have hc := (D.derivedCharacterInsideChief L hZL hcenter τ).centralCharacter_pullback
    (D.derivedInsideChiefEquiv L).symm.toMonoidHom
    (D.derivedInsideChiefEquiv L).symm.surjective
  have hh := (congrArg (fun f : Subgroup.center (D.chiefDerived L) →* ℂˣ => f z) hc).symm.trans
    (he.trans (congrArg (fun f : Subgroup.center (D.chiefDerived L) →* ℂˣ => f w) hc))
  have he' := hi hh
  apply Subtype.ext
  apply (D.derivedInsideChiefEquiv L).symm.injective
  exact congrArg (fun x : Subgroup.center (D.derivedInsideChief L) => x.val) he'

theorem derivedCharacter_homogeneous
    (τ : OrdinaryIrreducibleCharacter (D.chiefGroup L))
    (ξ : OrdinaryIrreducibleCharacter D.V) (v : ℕ)
    (hres : ∀ k : D.chiefGroup L,
      ξ.character (Subgroup.inclusion inf_le_right k) = (v : ℂ) * τ.character k) :
    ∀ n : D.chiefDerived L,
      ξ.character (Subgroup.inclusion (D.chiefDerived_le_V L) n) =
        (v : ℂ) * (D.derivedCharacter L hZL hcenter τ).character n :=
  fun n => hres (Subgroup.inclusion (D.chiefDerived_le_chiefGroup L) n)

omit [L.Normal] [Group.IsPerfect (L ⧸ Z.subgroupOf L)] in
theorem derivedCharacter_multiplicity_pos
    (τ : OrdinaryIrreducibleCharacter (D.chiefGroup L))
    (ξ : OrdinaryIrreducibleCharacter D.V) (v : ℕ)
    (hres : ∀ k : D.chiefGroup L,
      ξ.character (Subgroup.inclusion inf_le_right k) = (v : ℂ) * τ.character k) : 0 < v := by
  have hd := hres 1
  simp only [map_one, OrdinaryIrreducibleCharacter.character_one] at hd
  apply Nat.pos_of_ne_zero
  intro hv
  rw [hv, Nat.cast_zero, zero_mul] at hd
  exact (Nat.cast_ne_zero.mpr ξ.degree_pos.ne' : (ξ.degree : ℂ) ≠ 0) hd

/-- The actual ambient conjugation action of V fixes theta. Positivity of
the unchanged multiplicity is derived from the restriction, then cancelled. -/
theorem derivedCharacter_invariant
    (τ : OrdinaryIrreducibleCharacter (D.chiefGroup L))
    (ξ : OrdinaryIrreducibleCharacter D.V) (v : ℕ)
    (hres : ∀ k : D.chiefGroup L,
      ξ.character (Subgroup.inclusion inf_le_right k) = (v : ℂ) * τ.character k)
    (a : D.V) (n : D.chiefDerived L) :
    (D.derivedCharacter L hZL hcenter τ).character
        (conjugationAction (D.chiefDerived L) (a : A) n) =
      (D.derivedCharacter L hZL hcenter τ).character n := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr
    (D.derivedCharacter_multiplicity_pos L τ ξ v hres).ne' : (v : ℂ) ≠ 0)
  rw [← D.derivedCharacter_homogeneous L hZL hcenter τ ξ v hres,
    ← D.derivedCharacter_homogeneous L hZL hcenter τ ξ v hres]
  exact ξ.character_conj (Subgroup.inclusion (D.chiefDerived_le_V L) n) a

/-- The same prescribed character on N as an actual normal subgroup of V,
using the literal subgroup-of equivalence rather than a new realization. -/
def derivedCharacterInV (τ : OrdinaryIrreducibleCharacter (D.chiefGroup L)) :
    OrdinaryIrreducibleCharacter ((D.chiefDerived L).subgroupOf D.V) :=
  (D.derivedCharacter L hZL hcenter τ).pullbackOfEquiv
    (Subgroup.subgroupOfEquivOfLe (D.chiefDerived_le_V L))

theorem derivedCharacterInV_centralCharacter_injective
    (τ : OrdinaryIrreducibleCharacter (D.chiefGroup L))
    (hAbove : ∃ f : Representation.IntertwiningMap D.nu.representation
      (τ.representation.comp (Subgroup.inclusion (D.C_le_chiefGroup L hZL))), f ≠ 0) :
    Function.Injective (D.derivedCharacterInV L hZL hcenter τ).centralCharacter := by
  intro z w he
  have hc := (D.derivedCharacter L hZL hcenter τ).centralCharacter_pullback
    (Subgroup.subgroupOfEquivOfLe (D.chiefDerived_le_V L)).toMonoidHom
    (Subgroup.subgroupOfEquivOfLe (D.chiefDerived_le_V L)).surjective
  have hh := (congrArg (fun f : Subgroup.center ((D.chiefDerived L).subgroupOf D.V) →* ℂˣ =>
    f z) hc).symm.trans (he.trans (congrArg
      (fun f : Subgroup.center ((D.chiefDerived L).subgroupOf D.V) →* ℂˣ => f w) hc))
  have he' := D.derivedCharacter_centralCharacter_injective L hZL hcenter τ hAbove hh
  apply Subtype.ext
  apply (Subgroup.subgroupOfEquivOfLe (D.chiefDerived_le_V L)).injective
  exact congrArg (fun x : Subgroup.center (D.chiefDerived L) => x.val) he'

theorem derivedCharacterInV_homogeneous
    (τ : OrdinaryIrreducibleCharacter (D.chiefGroup L))
    (ξ : OrdinaryIrreducibleCharacter D.V) (v : ℕ)
    (hres : ∀ k : D.chiefGroup L,
      ξ.character (Subgroup.inclusion inf_le_right k) = (v : ℂ) * τ.character k)
    (n : (D.chiefDerived L).subgroupOf D.V) :
    ξ.character (n : D.V) = (v : ℂ) * (D.derivedCharacterInV L hZL hcenter τ).character n :=
  D.derivedCharacter_homogeneous L hZL hcenter τ ξ v hres
    (Subgroup.subgroupOfEquivOfLe (D.chiefDerived_le_V L) n)

theorem derivedCharacterInV_invariant
    (τ : OrdinaryIrreducibleCharacter (D.chiefGroup L))
    (ξ : OrdinaryIrreducibleCharacter D.V) (v : ℕ)
    (hres : ∀ k : D.chiefGroup L,
      ξ.character (Subgroup.inclusion inf_le_right k) = (v : ℂ) * τ.character k)
    (a : D.V) (n : (D.chiefDerived L).subgroupOf D.V) :
    (D.derivedCharacterInV L hZL hcenter τ).character
        (conjugationAction ((D.chiefDerived L).subgroupOf D.V) a n) =
      (D.derivedCharacterInV L hZL hcenter τ).character n :=
  D.derivedCharacter_invariant L hZL hcenter τ ξ v hres a
    (Subgroup.subgroupOfEquivOfLe (D.chiefDerived_le_V L) n)

end Feit.LadischReplacement.Data
