import Feit.CharacterTypes
import Feit.SemisimpleEndomorphisms

/-!
# Irreducibility of actual external tensor products

The literal character pairing on a product group factors into the two factor
pairings. Maschke's endomorphism criterion then proves irreducibility of the
actual external tensor representation. No tensor irreducibility assumption is
used.
-/

noncomputable section

open scoped TensorProduct

namespace Feit

section Pairings

variable {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]

theorem characterInnerProduct_externalProduct (f f' : G → ℂ) (g g' : H → ℂ) :
    characterInnerProduct (fun x : G × H => f x.1 * g x.2)
      (fun x : G × H => f' x.1 * g' x.2) =
      characterInnerProduct f f' * characterInnerProduct g g' := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let : Fintype H := Fintype.ofFinite H
  have hprodinst : Fintype.ofFinite (G × H) = (inferInstance : Fintype (G × H)) :=
    Subsingleton.elim _ _
  have hsum : (∑ x : G × H, (f' x.1 * g' x.2) * (f x.1⁻¹ * g x.2⁻¹)) =
      (∑ x : G, f' x * f x⁻¹) * ∑ y : H, g' y * g y⁻¹ := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ring
  unfold characterInnerProduct
  rw [hprodinst]
  change (Nat.card (G × H) : ℂ)⁻¹ *
    (∑ x : G × H, (f' x.1 * g' x.2) * (f x.1⁻¹ * g x.2⁻¹)) = _
  rw [hsum, Nat.card_prod, Nat.cast_mul, mul_inv_rev]
  ring

end Pairings

section EndCriterion

variable {G V : Type*} [Group G] [Finite G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]

omit [FiniteDimensional ℂ V] in
/-- A one-dimensional intertwining endomorphism space forces ordinary
irreducibility; the converse is Schur's lemma. -/
theorem irreducible_of_finrank_intertwining_self_eq_one
    (ρ : Representation ℂ G V)
    (h : Module.finrank ℂ (Representation.IntertwiningMap ρ ρ) = 1) :
    Representation.IsIrreducible ρ := by
  have hone : (1 : Representation.IntertwiningMap ρ ρ) ≠ 0 := by
    intro heq
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hv0 := congrArg (fun f : Representation.IntertwiningMap ρ ρ => f v) heq
    exact hv hv0
  apply irreducible_of_endomorphisms_zero_or_surjective ρ
  intro A
  obtain ⟨a, rfl⟩ := (finrank_eq_one_iff_of_nonzero' (1 : Representation.IntertwiningMap ρ ρ)
    hone).mp h A
  by_cases ha : a = 0
  · left
    simp [ha]
  · right
    intro v
    refine ⟨a⁻¹ • v, ?_⟩
    change a • (a⁻¹ • v) = v
    rw [smul_smul, mul_inv_cancel₀ ha, one_smul]

end EndCriterion

section ExternalTensor

variable {G H V W : Type*} [Group G] [Group H]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The external tensor product on the literal product acting group. -/
def externalTensor (ρ : Representation ℂ G V) (σ : Representation ℂ H W) :
    Representation ℂ (G × H) (V ⊗[ℂ] W) :=
  Representation.tprod (ρ.comp (MonoidHom.fst G H)) (σ.comp (MonoidHom.snd G H))

theorem externalTensor_tmul (ρ : Representation ℂ G V) (σ : Representation ℂ H W)
    (g : G) (h : H) (v : V) (w : W) :
    externalTensor ρ σ (g, h) (v ⊗ₜ[ℂ] w) = (ρ g v) ⊗ₜ[ℂ] (σ h w) := rfl

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem externalTensor_character (ρ : Representation ℂ G V) (σ : Representation ℂ H W) :
    (externalTensor ρ σ).character = fun x => ρ.character x.1 * σ.character x.2 := by
  rw [externalTensor, Representation.char_tensor]
  rfl

/-- The endomorphism-space dimension of an external tensor product is the
product of the two endomorphism-space dimensions. -/
theorem finrank_externalTensor_intertwining_self [Finite G] [Finite H]
    (ρ : Representation ℂ G V) (σ : Representation ℂ H W) :
    Module.finrank ℂ (Representation.IntertwiningMap (externalTensor ρ σ) (externalTensor ρ σ)) =
      Module.finrank ℂ (Representation.IntertwiningMap ρ ρ) *
        Module.finrank ℂ (Representation.IntertwiningMap σ σ) := by
  have h := characterInnerProduct_eq_finrank (externalTensor ρ σ) (externalTensor ρ σ)
  rw [externalTensor_character, characterInnerProduct_externalProduct,
    characterInnerProduct_eq_finrank, characterInnerProduct_eq_finrank] at h
  exact_mod_cast h.symm

/-- External tensor products of actual irreducible finite-group ordinary
representations are irreducible. -/
theorem externalTensor_irreducible [Finite G] [Finite H]
    (ρ : Representation ℂ G V) (σ : Representation ℂ H W)
    [Representation.IsIrreducible ρ] [Representation.IsIrreducible σ] :
    Representation.IsIrreducible (externalTensor ρ σ) := by
  let : Nontrivial ρ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  let : Nontrivial σ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ H) σ.asModule
  let : Nontrivial V := ρ.asModuleEquiv.symm.toEquiv.nontrivial
  let : Nontrivial W := σ.asModuleEquiv.symm.toEquiv.nontrivial
  have hpos : 0 < Module.finrank ℂ (V ⊗[ℂ] W) := by
    rw [Module.finrank_tensorProduct]
    exact Nat.mul_pos Module.finrank_pos Module.finrank_pos
  let : Nontrivial (V ⊗[ℂ] W) := Module.finrank_pos_iff.mp hpos
  apply irreducible_of_finrank_intertwining_self_eq_one
  rw [finrank_externalTensor_intertwining_self,
    Representation.IsIrreducible.finrank_intertwiningMap_self,
    Representation.IsIrreducible.finrank_intertwiningMap_self, Nat.one_mul]

end ExternalTensor

end Feit
