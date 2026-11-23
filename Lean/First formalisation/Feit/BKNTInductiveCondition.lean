import Feit.BKNTGaloisTriple
import Feit.ChiefFactorSource
import Mathlib.GroupTheory.SemidirectProduct

/-!+# Concrete semantic certificate for BKNT Definition 3.1

Source: arXiv:2507.19618v1, p. 11, with Definition 2.3 on p. 5.
The groups below are actual semidirect products. The orbit subgroup is
defined by literal Galois equations, not by the desired Theorem 4.3 result.
We use Mathlib's left automorphisms; these correspond to inverses of the
right automorphisms in BKNT's convention. Thus the simultaneous equation
is `sigma(chi(a x)) = chi(x)`.

The projective comparison is the explicit matrix certificate in
`BKNTGaloisTriple`. No witness for this condition, and no implication to
Theorem 4.3, is asserted without its separate published input below.
-/

noncomputable section
namespace Feit.BKNT

universe u
variable {X : Type u} [Group X] [Finite X]

def AutJointFix (χ : OrdinaryIrreducibleCharacter X) (a : MulAut X) (σ : Galois) : Prop :=
  ∀ x : X, σ (χ.closureCharacter (a x)) = χ.closureCharacter x

/-- The actual automorphisms preserving the indicated subgroup. -/
def subgroupAutomorphisms (U : Subgroup X) : Subgroup (MulAut X) where
  carrier := {a | ∀ x : X, a x ∈ U ↔ x ∈ U}
  one_mem' := by intro x; rfl
  mul_mem' := by
    intro a b ha hb x
    exact (ha (b x)).trans (hb x)
  inv_mem' := by
    intro a ha
    change ∀ x, a.symm x ∈ U ↔ x ∈ U
    intro x
    simpa only [MulEquiv.apply_symm_apply] using (ha (a.symm x)).symm

/-- Restriction is the actual subgroup automorphism, with its inverse. -/
def restrictedAutomorphism (U : Subgroup X) (a : subgroupAutomorphisms U) : MulAut U where
  toFun x := ⟨a.val x, (a.property x).mpr x.property⟩
  invFun x := ⟨a.val.symm x, (a.property (a.val.symm x)).mp
    (by simpa only [MulEquiv.apply_symm_apply] using x.property)⟩
  left_inv x := by apply Subtype.ext; exact a.val.symm_apply_apply x
  right_inv x := by apply Subtype.ext; exact a.val.apply_symm_apply x
  map_mul' x y := Subtype.ext (a.val.map_mul x y)

/-- The literal stabilizer of the Galois orbit. -/
def galoisOrbitAutomorphisms (χ : OrdinaryIrreducibleCharacter X) : Subgroup (MulAut X) where
  carrier := {a | ∃ σ : Galois, AutJointFix χ a σ}
  one_mem' := ⟨1, by intro x; rfl⟩
  mul_mem' := by
    rintro a b ⟨σ, hσ⟩ ⟨τ, hτ⟩
    refine ⟨τ * σ, ?_⟩
    intro x
    change τ (σ (χ.closureCharacter (a (b x)))) = χ.closureCharacter x
    rw [hσ, hτ]
  inv_mem' := by
    rintro a ⟨σ, hσ⟩
    refine ⟨σ⁻¹, ?_⟩
    intro x
    change σ.symm (χ.closureCharacter (a.symm x)) = χ.closureCharacter x
    have h := hσ (a.symm x)
    simp only [MulEquiv.apply_symm_apply] at h
    rw [← h, σ.symm_apply_apply]

def orbitAutomorphisms (χ : OrdinaryIrreducibleCharacter X) (U : Subgroup X) :
    Subgroup (MulAut X) := subgroupAutomorphisms U ⊓ galoisOrbitAutomorphisms χ

abbrev InductiveAmbient (χ : OrdinaryIrreducibleCharacter X) (U : Subgroup X) :=
  X ⋊[(orbitAutomorphisms χ U).subtype] (orbitAutomorphisms χ U)

instance (χ : OrdinaryIrreducibleCharacter X) (U : Subgroup X) :
    Finite (InductiveAmbient χ U) :=
  Finite.of_equiv (X × orbitAutomorphisms χ U) SemidirectProduct.equivProd.symm

def inductiveNormal (χ : OrdinaryIrreducibleCharacter X) (U : Subgroup X) :
    Subgroup (InductiveAmbient χ U) := SemidirectProduct.inl.range

instance (χ : OrdinaryIrreducibleCharacter X) (U : Subgroup X) :
    (inductiveNormal χ U).Normal := by
  change (SemidirectProduct.inl : X →* InductiveAmbient χ U).range.Normal
  rw [SemidirectProduct.range_inl_eq_ker_rightHom]
  infer_instance

def inductiveNormalEquiv (χ : OrdinaryIrreducibleCharacter X) (U : Subgroup X) :
    X ≃* inductiveNormal χ U where
  toFun x := ⟨SemidirectProduct.inl x, ⟨x, rfl⟩⟩
  invFun x := x.val.left
  left_inv _ := rfl
  right_inv x := by
    obtain ⟨y, hy⟩ := x.property
    apply Subtype.ext
    change SemidirectProduct.inl x.val.left = x.val
    rw [← hy]
    rfl
  map_mul' x y := Subtype.ext (map_mul SemidirectProduct.inl x y)

/-- The actual subgroup U semidirect the very same Galois-orbit group. -/
def inductiveLower (χ : OrdinaryIrreducibleCharacter X) (U : Subgroup X) :
    Subgroup (InductiveAmbient χ U) where
  carrier := {g | g.left ∈ U}
  one_mem' := U.one_mem
  mul_mem' := by
    intro g h hg hh
    exact U.mul_mem hg ((g.right.property.1 h.left).mpr hh)
  inv_mem' := by
    intro g hg
    exact (g.right⁻¹).property.1 g.left⁻¹ |>.mpr (U.inv_mem hg)

def inductiveLowerNormalEquiv (χ : OrdinaryIrreducibleCharacter X) (U : Subgroup X) :
    U ≃* (inductiveNormal χ U).subgroupOf (inductiveLower χ U) where
  toFun x := ⟨⟨SemidirectProduct.inl x.val, x.property⟩, ⟨x.val, rfl⟩⟩
  invFun x := ⟨x.val.val.left, x.val.property⟩
  left_inv _ := rfl
  right_inv x := by
    obtain ⟨y, hy⟩ := x.property
    change SemidirectProduct.inl y = x.val.val at hy
    apply Subtype.ext
    apply Subtype.ext
    change SemidirectProduct.inl x.val.val.left = x.val.val
    rw [← hy]
    rfl
  map_mul' x y := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_mul SemidirectProduct.inl x.val y.val

/-- Every clause of Definition 3.1 for the prescribed actual character.
The comparison field is concrete projective data, not a free relation. -/
structure InductiveCharacterCertificate (χ : OrdinaryIrreducibleCharacter X) where
  subgroup : Subgroup X
  proper : subgroup ≠ ⊤
  self_normalizing : Subgroup.normalizer (subgroup : Set X) = subgroup
  intravariant : ∀ a : MulAut X, ∃ x : X,
    subgroup.map a.toMonoidHom = subgroup.map (MulAut.conj x).toMonoidHom
  character : OrdinaryIrreducibleCharacter subgroup
  stabilizers : ∀ a : subgroupAutomorphisms subgroup, ∀ σ : Galois,
    AutJointFix χ a.val σ ↔ AutJointFix character (restrictedAutomorphism subgroup a) σ
  comparison : GaloisDominance (inductiveNormal χ subgroup) (inductiveLower χ subgroup)
    (χ.pullbackOfEquiv (inductiveNormalEquiv χ subgroup).symm)
    (character.pullbackOfEquiv (inductiveLowerNormalEquiv χ subgroup).symm)

/-- Definition 3.1 on a specified actual finite universal cover. -/
def InductiveFeitOnCover {S : Type u} [Group S]
    (_C : UniversalPerfectCentralCover X S) : Prop :=
  ∀ χ : OrdinaryIrreducibleCharacter X, Nonempty (InductiveCharacterCertificate χ)

/-- The specified-cover version, retaining cover existence and finiteness as
actual data. No invariance under changing cover models is claimed here. -/
def HasInductiveFeitCertificate (S : NonabelianFiniteSimpleGroup.{u}) : Prop :=
  ∃ T : FiniteUniversalCover S, InductiveFeitOnCover T.cover

/-- The exact remaining published implication, kept separate from the
semantic definition: BKNT Theorem 4.3 follows from Definition 3.1 for S.
This proposition is not instantiated by this module. -/
def Theorem43FromInductiveInput : Prop :=
  ∀ S : NonabelianFiniteSimpleGroup.{u}, HasInductiveFeitCertificate S → Theorem43Input S.Carrier

/-- Logical routing through the explicit published implication. -/
theorem compositionFactorBranchInputs_of_semantic_alternatives
    (published : Theorem43FromInductiveInput.{u})
    (G : Type u) [Group G] [Finite G]
    (h : ∀ S : NonabelianFiniteSimpleGroup.{u}, SimpleGroups.IsCompositionFactor G S →
      HasInductiveFeitCertificate S ∨ HasCyclotomicSource S) : CompositionFactorBranchInputs G := by
  intro S hS
  exact (h S hS).imp (published S) id

end Feit.BKNT
