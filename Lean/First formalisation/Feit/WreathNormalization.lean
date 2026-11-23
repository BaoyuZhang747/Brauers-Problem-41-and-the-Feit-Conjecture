import Feit.WreathProduct

/-!
# Normalizing transitive wreath coordinates

Choose actual group elements carrying a base point to each coordinate. After
conjugating the wreath embedding by their component maps, every component
belongs to the first-coordinate image of the point stabilizer. This is the
coordinate normalization in round-08 `red:components`.
-/

noncomputable section
namespace Feit.PermutationWreathProduct

variable {G H A I : Type*} [Group G] [Group H] [Group A]
  {a : A →* Equiv.Perm I} (w : G →* PermutationWreathProduct H a) (i₀ : I)

/-- The actual stabilizer under the permutation part of the wreath action. -/
def pointStabilizer : Subgroup G where
  carrier := {g | a (w g).right i₀ = i₀}
  one_mem' := by simp
  mul_mem' {x} {y} hx hy := by
    change a (w (x * y)).right i₀ = i₀
    rw [map_mul, mul_right, map_mul, Equiv.Perm.mul_apply]
    exact (congrArg (a (w x).right) hy).trans hx
  inv_mem' {g} hg := by
    apply (a (w g).right).injective
    simpa using hg.symm

/-- Evaluation of the component at the fixed point is a homomorphism on
the point stabilizer, for the actual wreath multiplication convention. -/
def stabilizerComponent : pointStabilizer w i₀ →* H where
  toFun g := (w g).left i₀
  map_one' := by simp
  map_mul' g h := by
    change (w (g.val * h.val)).left i₀ = _
    rw [map_mul, mul_left, h.property]

/-- Conjugation by the tuple of component identifications. -/
def normalizedHom (u : I → H) : G →* PermutationWreathProduct H a :=
  (MulAut.conj (baseEmbedding (rho := a) u)⁻¹).toMonoidHom.comp w

@[simp]
theorem normalizedHom_right (u : I → H) (g : G) :
    (normalizedHom w u g).right = (w g).right := by
  simp [normalizedHom]

@[simp]
theorem normalizedHom_left (u : I → H) (g : G) (i : I) :
    (normalizedHom w u g).left i =
      (u (a (w g).right i))⁻¹ * (w g).left i * u i := by
  simp [normalizedHom]

/-- An actual stabilizer element expresses each normalized component. -/
theorem normalized_component_mem_range
    (r : I → G) (hr : ∀ i, a (w (r i)).right i₀ = i)
    (g : G) (i : I) :
    (normalizedHom w (fun j => (w (r j)).left i₀) g).left i ∈
      (stabilizerComponent w i₀).range := by
  let j := a (w g).right i
  let h := (r j)⁻¹ * g * r i
  have hh : h ∈ pointStabilizer w i₀ := by
    change a (w h).right i₀ = i₀
    simp only [h, map_mul, map_inv, mul_right, inv_right,
      Equiv.Perm.mul_apply, hr]
    apply (a (w (r j)).right).injective
    simp [hr, j]
  refine ⟨⟨h, hh⟩, ?_⟩
  change (w h).left i₀ = _
  rw [normalizedHom_left]
  simp only [h, map_mul, map_inv, mul_left, inv_left, hr]
  have hji : (a (w (r j)).right)⁻¹ (a (w g).right i) = i₀ := by
    exact (a (w (r j)).right).symm_apply_eq.mpr (hr j).symm
  rw [hji]

/-- Every normalized component lies in the same actual point-stabilizer
image. The inclusion is derived from the transporting elements. -/
theorem normalizedHom_range_le
    (r : I → G) (hr : ∀ i, a (w (r i)).right i₀ = i) :
    (normalizedHom w (fun j => (w (r j)).left i₀)).range ≤
      coefficientSubgroup (stabilizerComponent w i₀).range := by
  rintro _ ⟨g, rfl⟩ i
  exact normalized_component_mem_range w i₀ r hr g i

/-- Transitivity alone supplies the coordinate change used above. -/
theorem exists_normalizedHom_range_le
    (htrans : ∀ i, ∃ g : G, a (w g).right i₀ = i) :
    ∃ u : I → H, (normalizedHom w u).range ≤
      coefficientSubgroup (stabilizerComponent w i₀).range := by
  choose r hr using htrans
  exact ⟨fun j => (w (r j)).left i₀, normalizedHom_range_le w i₀ r hr⟩

end Feit.PermutationWreathProduct
