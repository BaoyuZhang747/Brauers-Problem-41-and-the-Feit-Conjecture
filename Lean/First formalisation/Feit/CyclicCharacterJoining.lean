import Mathlib.GroupTheory.SemidirectProduct

/-!
# Joining actual quotient characters

This is the group-theoretic joining step of `exc:cyclic-joining` in
`odd_extensions.tex`. For actual complementary subgroups of an abelian
group, restriction on linear characters is a multiplicative equivalence.
It commutes with every coefficient automorphism. Consequently two local
coboundary constants join to one global constant chosen before the
coefficient automorphism. Coprime subgroup orders and the order product
give the required complement without assuming the character equivalence.

No existence of irreducible-character extensions is asserted here.
-/

noncomputable section
namespace Feit.CyclicCharacterJoining

variable {G U : Type*} [CommGroup G] [CommGroup U]
  (H K : Subgroup G) (hcomp : H.IsComplement' K)

/-- Multiplication identifies the actual complementary subgroups with G. -/
def productEquiv : H × K ≃* G :=
  MulEquiv.ofBijective (H.subtype.coprod K.subtype) hcomp

@[simp] theorem productEquiv_apply (x : H × K) :
    productEquiv H K hcomp x = (x.1 : G) * (x.2 : G) := rfl

@[simp] theorem productEquiv_symm_left (h : H) :
    (productEquiv H K hcomp).symm h = (h, 1) := by
  apply (productEquiv H K hcomp).injective
  simp

@[simp] theorem productEquiv_symm_right (k : K) :
    (productEquiv H K hcomp).symm k = (1, k) := by
  apply (productEquiv H K hcomp).injective
  simp

/-- The unique character with the prescribed restrictions. -/
def join (χH : H →* U) (χK : K →* U) : G →* U :=
  (χH.coprod χK).comp (productEquiv H K hcomp).symm.toMonoidHom

@[simp] theorem join_left (χH : H →* U) (χK : K →* U) (h : H) :
    join H K hcomp χH χK h = χH h := by
  simp [join]

@[simp] theorem join_right (χH : H →* U) (χK : K →* U) (k : K) :
    join H K hcomp χH χK k = χK k := by
  simp [join]

include hcomp in
theorem hom_ext {χ ψ : G →* U}
    (hH : χ.comp H.subtype = ψ.comp H.subtype)
    (hK : χ.comp K.subtype = ψ.comp K.subtype) : χ = ψ := by
  ext g
  obtain ⟨⟨h, k⟩, rfl⟩ := hcomp.surjective g
  change χ ((h : G) * (k : G)) = ψ ((h : G) * (k : G))
  rw [map_mul, map_mul]
  exact congrArg₂ (· * ·) (DFunLike.congr_fun hH h) (DFunLike.congr_fun hK k)

/-- Literal restriction to the two subgroups is the character-group
isomorphism, rather than an abstract isomorphism of groups of equal size. -/
def restrictionEquiv : (G →* U) ≃* ((H →* U) × (K →* U)) where
  toFun χ := (χ.comp H.subtype, χ.comp K.subtype)
  invFun χ := join H K hcomp χ.1 χ.2
  left_inv χ := by
    apply hom_ext H K hcomp <;> ext x <;> simp
  right_inv χ := by
    apply Prod.ext <;> ext x <;> simp
  map_mul' χ ψ := by
    apply Prod.ext <;> ext x <;> rfl

@[simp] theorem restrictionEquiv_apply (χ : G →* U) :
    restrictionEquiv H K hcomp χ = (χ.comp H.subtype, χ.comp K.subtype) := rfl

/-- Coefficient automorphisms commute with the actual joining operation. -/
theorem join_coefficient (σ : MulAut U) (χH : H →* U) (χK : K →* U) :
    σ.toMonoidHom.comp (join H K hcomp χH χK) =
      join H K hcomp (σ.toMonoidHom.comp χH) (σ.toMonoidHom.comp χK) := by
  apply hom_ext H K hcomp <;> ext x <;> simp

variable {Γ : Type*} [Group Γ] (u : Γ →* MulAut U)

include hcomp in
/-- Local coboundary constants on the two actual factors determine a
single global linear character. The cocycle identity is not needed for
this joining step. -/
theorem join_coboundaries (c : Γ → (G →* U))
    (bH : H →* U) (bK : K →* U)
    (hH : ∀ σ, (c σ).comp H.subtype = (u σ).toMonoidHom.comp bH * bH⁻¹)
    (hK : ∀ σ, (c σ).comp K.subtype = (u σ).toMonoidHom.comp bK * bK⁻¹) :
    ∃ b : G →* U, b.comp H.subtype = bH ∧ b.comp K.subtype = bK ∧
      ∀ σ, c σ = (u σ).toMonoidHom.comp b * b⁻¹ := by
  refine ⟨join H K hcomp bH bK, ?_, ?_, ?_⟩
  · ext h
    exact join_left H K hcomp bH bK h
  · ext k
    exact join_right H K hcomp bH bK k
  · intro σ
    apply hom_ext H K hcomp
    · ext h
      have hh := DFunLike.congr_fun (hH σ) h
      simpa using hh
    · ext k
      have hk := DFunLike.congr_fun (hK σ) k
      simpa using hk

section Coprime
variable [Finite G]

/-- Coprime actual subgroup orders construct the literal restriction
equivalence used for the primary factors of a finite cyclic quotient. -/
def coprimeRestrictionEquiv
    (hcard : Nat.card H * Nat.card K = Nat.card G)
    (hcoprime : (Nat.card H).Coprime (Nat.card K)) :
    (G →* U) ≃* ((H →* U) × (K →* U)) :=
  restrictionEquiv H K (Subgroup.isComplement'_of_coprime hcard hcoprime)

theorem coprime_join_coboundaries
    (hcard : Nat.card H * Nat.card K = Nat.card G)
    (hcoprime : (Nat.card H).Coprime (Nat.card K))
    (c : Γ → (G →* U)) (bH : H →* U) (bK : K →* U)
    (hH : ∀ σ, (c σ).comp H.subtype = (u σ).toMonoidHom.comp bH * bH⁻¹)
    (hK : ∀ σ, (c σ).comp K.subtype = (u σ).toMonoidHom.comp bK * bK⁻¹) :
    ∃ b : G →* U, b.comp H.subtype = bH ∧ b.comp K.subtype = bK ∧
      ∀ σ, c σ = (u σ).toMonoidHom.comp b * b⁻¹ :=
  join_coboundaries H K (Subgroup.isComplement'_of_coprime hcard hcoprime) u c bH bK hH hK

end Coprime
end Feit.CyclicCharacterJoining
