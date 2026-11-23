import Feit.FiniteModelSteinbergR11

/-! WORK ONLY: the proposed general-field background statements.
The actual finite-model Domain is unchanged. The ambient algebraically
closed field may have transcendental elements over the finite field.
The differential/closed-orbit source argument is a separate review gate;
neither a theorem, input registration nor inhabitant is asserted here. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.FiniteModelSteinbergGeneralR11
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8

/-- Lang surjectivity on the actual field points, with the same finite model. -/
def LangStatement : Prop :=
  ∀ (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L]
    [IsAlgClosed L]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G),
    FiniteModelSteinbergR11.Domain F L G sigma →
      Function.Surjective (fun g : base L ⟶ G.X => g⁻¹ * pointEnd L sigma g)

/-- Separate finiteness of the literal fixed-point subgroup. -/
def FiniteFixedStatement : Prop :=
  ∀ (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L]
    [IsAlgClosed L]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G),
    FiniteModelSteinbergR11.Domain F L G sigma → Finite (fixedPoints L sigma)

end Feit.FiniteModelSteinbergGeneralR11
