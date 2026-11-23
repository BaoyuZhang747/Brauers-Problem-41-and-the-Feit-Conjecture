import Feit.NormalBaseGeometry
import Feit.CentralInertiaInduction

/-!
# Actual induced characters in the normal-base geometry

The lower inertia condition is derived by restricting the given inertia
condition to the actual product subgroup and using its proved intersection
with the upper group. Central constituents and their intertwiners transport
through the subgroup identifications, so induced irreducibility is a theorem.
-/

noncomputable section

namespace Feit.NormalBase

variable {A : Type*} [Group A] (V U C D : Subgroup A)
  (hUV : U ≤ V) (hCU : C ≤ U) (hUD : U ≤ D)

def characterInSubgroup (χ : OrdinaryIrreducibleCharacter U) :
    OrdinaryIrreducibleCharacter (U.subgroupOf D) :=
  χ.pullbackOfEquiv (Subgroup.subgroupOfEquivOfLe hUD)

@[simp] theorem characterInSubgroup_character (χ : OrdinaryIrreducibleCharacter U)
    (u : U.subgroupOf D) :
    (characterInSubgroup U D hUD χ).character u =
      χ.character (Subgroup.subgroupOfEquivOfLe hUD u) := rfl

include hUV in
theorem lower_subgroupOf_eq (hinter : D ⊓ V = U) :
    U.subgroupOf D = V.subgroupOf D := by
  ext x
  change (x : A) ∈ U ↔ (x : A) ∈ V
  constructor
  · exact fun hx => hUV hx
  · intro hx
    rw [← hinter]
    exact ⟨x.property, hx⟩

include hUV in
theorem lower_subgroupOf_normal [V.Normal] (hinter : D ⊓ V = U) :
    (U.subgroupOf D).Normal := by
  rw [lower_subgroupOf_eq V U D hUV hinter]
  infer_instance

include hUV hCU in
theorem central_in_subgroup
    (hcentral : ∀ c : C, Subgroup.inclusion (hCU.trans hUV) c ∈ Subgroup.center V) :
    ∀ c : C.subgroupOf D,
      Subgroup.inclusion (Subgroup.comap_mono hCU) c ∈ Subgroup.center (U.subgroupOf D) := by
  intro c
  apply Subgroup.mem_center_iff.mpr
  intro u
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun v : V => (v : A))
    (Subgroup.mem_center_iff.mp (hcentral ⟨((c : D) : A), c.property⟩)
      ⟨((u : D) : A), hUV u.property⟩)

include hCU hUD in
theorem above_in_subgroup (χ : OrdinaryIrreducibleCharacter U)
    (ν : OrdinaryIrreducibleCharacter C)
    (hAbove : ∃ f : Representation.IntertwiningMap ν.representation
      (χ.representation.comp (Subgroup.inclusion hCU)), f ≠ 0) :
    ∃ f : Representation.IntertwiningMap
      (characterInSubgroup C D (hCU.trans hUD) ν).representation
      ((characterInSubgroup U D hUD χ).representation.comp
        (Subgroup.inclusion (Subgroup.comap_mono hCU))), f ≠ 0 := by
  obtain ⟨f, hf⟩ := hAbove
  let F : Representation.IntertwiningMap
      (characterInSubgroup C D (hCU.trans hUD) ν).representation
      ((characterInSubgroup U D hUD χ).representation.comp
        (Subgroup.inclusion (Subgroup.comap_mono hCU))) :=
    ⟨f.toLinearMap, fun c => f.isIntertwining' (Subgroup.subgroupOfEquivOfLe
      (hCU.trans hUD) c)⟩
  refine ⟨F, ?_⟩
  intro hF
  apply hf
  apply Representation.IntertwiningMap.ext
  have hz := congrArg (fun q => q.toLinearMap) hF
  exact hz

include hCU hUD in
theorem inertia_in_subgroup [C.Normal] (hinter : D ⊓ V = U)
    (ν : OrdinaryIrreducibleCharacter C)
    (hinertia : ∀ x : A,
      (∀ c : C, ν.character (NormalInductionCriterion.normalConjugation C x c) =
        ν.character c) → x ∈ V) :
    ∀ x : D,
      (∀ c : C.subgroupOf D,
        (characterInSubgroup C D (hCU.trans hUD) ν).character
          (NormalInductionCriterion.normalConjugation (C.subgroupOf D) x c) =
        (characterInSubgroup C D (hCU.trans hUD) ν).character c) → x ∈ U.subgroupOf D := by
  intro x hx
  change (x : A) ∈ U
  rw [← hinter]
  refine ⟨x.property, hinertia x ?_⟩
  intro c
  have hc := hx ((Subgroup.subgroupOfEquivOfLe (hCU.trans hUD)).symm c)
  exact hc

variable [Fintype A] [V.Normal] [C.Normal]

/-- The lower induced ordinary character in the actual product ambient
subgroup, with normality and inertia derived from the intersection identity. -/
def lowerInduced (χ : OrdinaryIrreducibleCharacter U) (ν : OrdinaryIrreducibleCharacter C)
    (hinter : D ⊓ V = U)
    (hcentral : ∀ c : C, Subgroup.inclusion (hCU.trans hUV) c ∈ Subgroup.center V)
    (hAbove : ∃ f : Representation.IntertwiningMap ν.representation
      (χ.representation.comp (Subgroup.inclusion hCU)), f ≠ 0)
    (hinertia : ∀ x : A,
      (∀ c : C, ν.character (NormalInductionCriterion.normalConjugation C x c) =
        ν.character c) → x ∈ V) : OrdinaryIrreducibleCharacter D := by
  letI : Fintype D := Fintype.ofFinite D
  letI : (U.subgroupOf D).Normal := lower_subgroupOf_normal V U D hUV hinter
  exact ordinaryInducedOfCentralAbove (U.subgroupOf D) (C.subgroupOf D)
    (Subgroup.comap_mono hCU) (central_in_subgroup V U C D hUV hCU hcentral)
    (characterInSubgroup U D hUD χ) (characterInSubgroup C D (hCU.trans hUD) ν)
    (above_in_subgroup U C D hCU hUD χ ν hAbove)
    (inertia_in_subgroup V U C D hCU hUD hinter ν hinertia)

theorem lowerInduced_character (χ : OrdinaryIrreducibleCharacter U)
    (ν : OrdinaryIrreducibleCharacter C) (hinter : D ⊓ V = U)
    (hcentral : ∀ c : C, Subgroup.inclusion (hCU.trans hUV) c ∈ Subgroup.center V)
    (hAbove : ∃ f : Representation.IntertwiningMap ν.representation
      (χ.representation.comp (Subgroup.inclusion hCU)), f ≠ 0)
    (hinertia : ∀ x : A,
      (∀ c : C, ν.character (NormalInductionCriterion.normalConjugation C x c) =
        ν.character c) → x ∈ V) :
    (lowerInduced V U C D hUV hCU hUD χ ν hinter hcentral hAbove hinertia).character =
      inducedCharacterFunction (U.subgroupOf D) (characterInSubgroup U D hUD χ).character := by
  let : Fintype D := Fintype.ofFinite D
  let : (U.subgroupOf D).Normal := lower_subgroupOf_normal V U D hUV hinter
  unfold lowerInduced
  exact ordinaryInducedOfCentralAbove_character _ _ _ _ _ _ _ _

section Product

variable (Z : Subgroup A) [Z.Normal]

/-- The lower ordinary induced character for `D=UZ`. The intersection
identity and lower inertia are proved, not supplied. -/
def lowerProductInduced (hC : V ⊓ Z ≤ U)
    (χ : OrdinaryIrreducibleCharacter U) (ν : OrdinaryIrreducibleCharacter ↥(V ⊓ Z))
    (hcentral : ∀ c : ↥(V ⊓ Z), Subgroup.inclusion inf_le_left c ∈ Subgroup.center V)
    (hAbove : ∃ f : Representation.IntertwiningMap ν.representation
      (χ.representation.comp (Subgroup.inclusion hC)), f ≠ 0)
    (hinertia : ∀ x : A,
      (∀ c : ↥(V ⊓ Z), ν.character (NormalInductionCriterion.normalConjugation (V ⊓ Z) x c) =
        ν.character c) → x ∈ V) : OrdinaryIrreducibleCharacter ↥(U ⊔ Z) :=
  lowerInduced V U (V ⊓ Z) (U ⊔ Z) hUV hC le_sup_left χ ν
    (product_inf_eq U V Z hUV hC) hcentral hAbove hinertia

theorem lowerProductInduced_character (hC : V ⊓ Z ≤ U)
    (χ : OrdinaryIrreducibleCharacter U) (ν : OrdinaryIrreducibleCharacter ↥(V ⊓ Z))
    (hcentral : ∀ c : ↥(V ⊓ Z), Subgroup.inclusion inf_le_left c ∈ Subgroup.center V)
    (hAbove : ∃ f : Representation.IntertwiningMap ν.representation
      (χ.representation.comp (Subgroup.inclusion hC)), f ≠ 0)
    (hinertia : ∀ x : A,
      (∀ c : ↥(V ⊓ Z), ν.character (NormalInductionCriterion.normalConjugation (V ⊓ Z) x c) =
        ν.character c) → x ∈ V) :
    (lowerProductInduced V U hUV Z hC χ ν hcentral hAbove hinertia).character =
      inducedCharacterFunction (U.subgroupOf (U ⊔ Z))
        (characterInSubgroup U (U ⊔ Z) le_sup_left χ).character :=
  lowerInduced_character V U (V ⊓ Z) (U ⊔ Z) hUV hC le_sup_left χ ν
    (product_inf_eq U V Z hUV hC) hcentral hAbove hinertia

end Product

section ActionPreimage

variable (Z N : Subgroup A) [Z.Normal] [N.Normal]
  (B : Subgroup (MulAut N)) (hZ : Z ≤ Subgroup.centralizer N)

/-- The lower induced irreducible for the actual action-preimage group in
the matched-pair normal-base construction. -/
def actionPreimageInduced
    (χ : OrdinaryIrreducibleCharacter (actionPreimage V N B))
    (ν : OrdinaryIrreducibleCharacter ↥(V ⊓ Z))
    (hcentral : ∀ c : ↥(V ⊓ Z), Subgroup.inclusion inf_le_left c ∈ Subgroup.center V)
    (hAbove : ∃ f : Representation.IntertwiningMap ν.representation
      (χ.representation.comp (Subgroup.inclusion (intersection_le_actionPreimage V Z N B hZ))),
        f ≠ 0)
    (hinertia : ∀ x : A,
      (∀ c : ↥(V ⊓ Z), ν.character (NormalInductionCriterion.normalConjugation (V ⊓ Z) x c) =
        ν.character c) → x ∈ V) :
    OrdinaryIrreducibleCharacter ↥(actionPreimage V N B ⊔ Z) :=
  lowerProductInduced V (actionPreimage V N B) (actionPreimage_le V N B) Z
    (intersection_le_actionPreimage V Z N B hZ) χ ν hcentral hAbove hinertia

theorem actionPreimageInduced_character
    (χ : OrdinaryIrreducibleCharacter (actionPreimage V N B))
    (ν : OrdinaryIrreducibleCharacter ↥(V ⊓ Z))
    (hcentral : ∀ c : ↥(V ⊓ Z), Subgroup.inclusion inf_le_left c ∈ Subgroup.center V)
    (hAbove : ∃ f : Representation.IntertwiningMap ν.representation
      (χ.representation.comp (Subgroup.inclusion (intersection_le_actionPreimage V Z N B hZ))),
        f ≠ 0)
    (hinertia : ∀ x : A,
      (∀ c : ↥(V ⊓ Z), ν.character (NormalInductionCriterion.normalConjugation (V ⊓ Z) x c) =
        ν.character c) → x ∈ V) :
    (actionPreimageInduced V Z N B hZ χ ν hcentral hAbove hinertia).character =
      inducedCharacterFunction ((actionPreimage V N B).subgroupOf (actionPreimage V N B ⊔ Z))
        (characterInSubgroup (actionPreimage V N B) (actionPreimage V N B ⊔ Z)
          le_sup_left χ).character :=
  lowerProductInduced_character V (actionPreimage V N B) (actionPreimage_le V N B) Z
    (intersection_le_actionPreimage V Z N B hZ) χ ν hcentral hAbove hinertia

end ActionPreimage

end Feit.NormalBase
