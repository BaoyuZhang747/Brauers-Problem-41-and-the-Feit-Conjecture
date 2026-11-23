import Feit.CyclicComplexGeneratorPowerR23

/-! A small fixed-carrier boundary for the existing generator-power equation.
The four-divisibility condition and every vector equation remain literal. -/
namespace Feit.CyclicComplexPowerLawR23
variable {K G V W : Type*} [Field K] [Monoid G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

def Holds (q : V →ₗ[K] W) (R : Representation K G V) (g : G)
    (D : Module.End K W) : Prop :=
  ∀ (m : ℕ), 4 ∣ m → ∀ x, q (R (g ^ m) x) = (D ^ m) (q x)

end Feit.CyclicComplexPowerLawR23
