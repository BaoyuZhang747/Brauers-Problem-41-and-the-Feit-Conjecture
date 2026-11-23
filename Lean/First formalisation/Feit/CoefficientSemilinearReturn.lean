import Feit.CyclotomicCharacterMatrixReturn

/-! A trace return constructs a genuine semilinear return on the original
finite-dimensional coefficient representation. Character equality first
descends an invertible intertwiner to that coefficient field; entrywise
coefficient conjugation then supplies the semilinear map. -/

noncomputable section
namespace Feit

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {F G ι : Type*} [Field F] [Group G] [Finite G]
  [Fintype ι] [DecidableEq ι]

def coordinateSemilinear (γ : F ≃+* F) :
    (ι → F) ≃ₛₗ[RingHomClass.toRingHom γ] (ι → F) where
  toFun x i := γ (x i)
  invFun x i := γ.symm (x i)
  left_inv x := by ext i; exact γ.symm_apply_apply (x i)
  right_inv x := by ext i; exact γ.apply_symm_apply (x i)
  map_add' x y := by ext i; exact map_add γ (x i) (y i)
  map_smul' a x := by ext i; exact map_mul γ a (x i)

omit [Finite G] in
theorem coordinateSemilinear_intertwines (γ : F ≃+* F)
    (ρ : Representation F G (ι → F)) (g : G) (x : ι → F) :
    coordinateSemilinear γ (ρ g x) =
      coordinateScalarExtension γ.toRingHom ρ g (coordinateSemilinear γ x) := by
  funext i
  change γ.toRingHom (ρ g x i) =
    Matrix.mulVec ((LinearMap.toMatrix' (ρ g)).map γ.toRingHom) (γ.toRingHom ∘ x) i
  rw [← RingHom.map_mulVec, LinearMap.toMatrix'_mulVec]

/-- No semilinear map or matrix return is supplied: the literal trace
identity produces it over the original coefficient field. -/
theorem exists_semilinear_return_of_trace
    (φ : F →+* ℂ) (ρ : Representation F G (ι → F))
    [Representation.IsIrreducible (coordinateScalarExtension φ ρ)]
    (γ : F ≃+* F) (ν : G →* Fˣ)
    (htrace : ∀ g, γ (ρ.character g) = (ν g : F) * ρ.character g) :
    ∃ e : (ι → F) ≃ₛₗ[RingHomClass.toRingHom γ] (ι → F),
      ∀ g x, e (ρ g x) = (ν g : F) • ρ g (e x) := by
  let ρσ := coordinateScalarExtension γ.toRingHom ρ
  let τ := WreathTensor.scalarTwist ν ρ
  let : Representation.IsIrreducible (coordinateScalarExtension φ ρσ) :=
    coordinateScalarExtension_irreducible_twice φ γ.toRingHom ρ
  have hc : (coordinateScalarExtension φ ρσ).character =
      (coordinateScalarExtension φ τ).character := by
    funext g
    rw [coordinateScalarExtension_character φ ρσ,
      coordinateScalarExtension_character φ τ]
    apply congrArg φ
    change (coordinateScalarExtension γ.toRingHom ρ).character g =
      (WreathTensor.scalarTwist ν ρ).character g
    rw [coordinateScalarExtension_character]
    change γ (ρ.character g) = LinearMap.trace F _ ((ν g : F) • ρ g)
    rw [map_smul]
    exact htrace g
  obtain ⟨T⟩ := coefficientEquiv_of_complex_character_eq φ ρσ τ hc
  refine ⟨(coordinateSemilinear γ).trans T.toLinearEquiv, ?_⟩
  intro g x
  change T (coordinateSemilinear γ (ρ g x)) =
    (ν g : F) • ρ g (T (coordinateSemilinear γ x))
  rw [coordinateSemilinear_intertwines]
  exact congrArg (fun f => f (coordinateSemilinear γ x)) (T.isIntertwining' g)

end Feit
