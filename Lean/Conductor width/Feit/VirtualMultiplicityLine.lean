import Feit.VirtualMultiplicity

/-! A genuine representation on a one-dimensional space is its determinant line. -/

noncomputable section
namespace Feit.VirtualMultiplicity

variable {K G V : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The determinant line of an actual finite-dimensional representation. -/
def determinantLine (R : Representation K G V) : G →* Kˣ :=
  (Units.map (LinearMap.det : Module.End K V →* K)).comp R.asGroupHom

omit [FiniteDimensional K V] in
@[simp] theorem determinantLine_coe (R : Representation K G V) (g : G) :
    (determinantLine R g : K) = LinearMap.det (R g) := rfl

/-- In dimension one every operator is the scalar supplied by this genuine line character. -/
theorem eq_determinantLine_smul (R : Representation K G V)
    (hdim : Module.finrank K V = 1) (g : G) :
    R g = (determinantLine R g : K) • (1 : Module.End K V) := by
  obtain ⟨a, ha, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hdim (R g)
  have hdet : LinearMap.det (R g) = a := by
    rw [ha, LinearMap.det_smul]
    simp [hdim]
  rw [determinantLine_coe, hdet]
  exact ha

end Feit.VirtualMultiplicity
