import Feit.ModularBlockUnion

/-! Actual quotient group-algebra maps and actual representation inflation.
The block support theorem assumes two genuine blocks and equality of their
idempotents under the actual algebra map. It does not assert that primitive
idempotents remain primitive, any block bijection, or a defect correspondence.
The compatibility holds for every normal quotient, hence for central quotients. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.ModularBlocks.QuotientInflationR2
universe u
variable {K G H V : Type u} [Field K] [Group G] [Group H]
  [AddCommGroup V] [Module K V]

/-- Send the actual group basis along the given group homomorphism. -/
def groupAlgebraMap (f : G →* H) : MonoidAlgebra K G →ₐ[K] MonoidAlgebra K H :=
  MonoidAlgebra.mapDomainAlgHom K K f

@[simp] theorem groupAlgebraMap_single (f : G →* H) (g : G) (a : K) :
    groupAlgebraMap f (MonoidAlgebra.single g a) = MonoidAlgebra.single (f g) a := by
  simp [groupAlgebraMap, MonoidAlgebra.mapDomainAlgHom]

theorem groupAlgebraMap_surjective (f : G →* H) (hf : Function.Surjective f) :
    Function.Surjective (groupAlgebraMap (K := K) f) := by
  intro x
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩
  | single h a =>
    obtain ⟨g, rfl⟩ := hf h
    exact ⟨MonoidAlgebra.single g a, groupAlgebraMap_single f g a⟩

/-- Inflation is the literal composition of the original representation. -/
def inflation (f : G →* H) (ρ : Representation K H V) : Representation K G V :=
  ρ.comp f

@[simp] theorem inflation_apply (f : G →* H) (ρ : Representation K H V) (g : G) :
    inflation f ρ g = ρ (f g) := rfl

/-- The actual action on all algebra elements, proved on the actual group basis. -/
theorem inflation_asAlgebraHom (f : G →* H) (ρ : Representation K H V)
    (x : MonoidAlgebra K G) :
    (inflation f ρ).asAlgebraHom x = ρ.asAlgebraHom (groupAlgebraMap f x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single g a =>
    simp [Representation.asAlgebraHom_single, inflation]

/-- Full module support is exactly identity of the actual algebra operator. -/
theorem supports_iff_asAlgebraHom (b : Block K G) (ρ : Representation K G V) :
    Supports b ρ ↔ ρ.asAlgebraHom b.val = 1 := by
  constructor
  · intro h
    ext v
    change ρ.asAlgebraHom b.val v = v
    have he := congrArg ρ.asModuleEquiv (h (ρ.asModuleEquiv.symm v))
    simpa only [Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply] using he
  · intro h v
    apply ρ.asModuleEquiv.injective
    rw [Representation.asModuleEquiv_map_smul, h]
    rfl

/-- Genuine corresponding blocks have exactly the same full support under
inflation on the unchanged coefficient space and representation model. -/
theorem supports_inflation_iff (f : G →* H) (b : Block K G) (B : Block K H)
    (hmap : groupAlgebraMap f b.val = B.val) (ρ : Representation K H V) :
    Supports b (inflation f ρ) ↔ Supports B ρ := by
  rw [supports_iff_asAlgebraHom, supports_iff_asAlgebraHom, inflation_asAlgebraHom, hmap]

variable (Z : Subgroup G) [Z.Normal]

/-- The algebra map induced by the literal quotient G/Z. -/
def quotientAlgebraMap : MonoidAlgebra K G →ₐ[K] MonoidAlgebra K (G ⧸ Z) :=
  groupAlgebraMap (QuotientGroup.mk' Z)

@[simp] theorem quotientAlgebraMap_single (g : G) (a : K) :
    quotientAlgebraMap Z (MonoidAlgebra.single g a) =
      MonoidAlgebra.single (QuotientGroup.mk' Z g) a :=
  groupAlgebraMap_single _ _ _

theorem quotientAlgebraMap_surjective : Function.Surjective (quotientAlgebraMap (K := K) Z) :=
  groupAlgebraMap_surjective (QuotientGroup.mk' Z) (QuotientGroup.mk'_surjective Z)

def quotientInflation (ρ : Representation K (G ⧸ Z) V) : Representation K G V :=
  inflation (QuotientGroup.mk' Z) ρ

@[simp] theorem quotientInflation_apply (ρ : Representation K (G ⧸ Z) V) (g : G) :
    quotientInflation Z ρ g = ρ (QuotientGroup.mk' Z g) := rfl

theorem quotientInflation_trivial_on_normal (ρ : Representation K (G ⧸ Z) V) (z : Z) :
    quotientInflation Z ρ z.val = 1 := by
  have hz : QuotientGroup.mk' Z z.val = 1 := (QuotientGroup.eq_one_iff z.val).mpr z.property
  change ρ (QuotientGroup.mk' Z z.val) = 1
  rw [hz, map_one]

theorem quotientInflation_asAlgebraHom (ρ : Representation K (G ⧸ Z) V)
    (x : MonoidAlgebra K G) :
    (quotientInflation Z ρ).asAlgebraHom x = ρ.asAlgebraHom (quotientAlgebraMap Z x) :=
  inflation_asAlgebraHom _ _ _

theorem supports_quotientInflation_iff (b : Block K G) (B : Block K (G ⧸ Z))
    (hmap : quotientAlgebraMap Z b.val = B.val) (ρ : Representation K (G ⧸ Z) V) :
    Supports b (quotientInflation Z ρ) ↔ Supports B ρ :=
  supports_inflation_iff _ b B hmap ρ

end Feit.ModularBlocks.QuotientInflationR2
