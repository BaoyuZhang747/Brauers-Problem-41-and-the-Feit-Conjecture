import Feit.GroupSchemeFixedPointActionR8
import Feit.ImportedAlgebraicGeometryPropertiesR6
import Feit.ScalarExtensionHopfPullbackR7
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! WORK ONLY: a precise proposed general finite-model Lang interface.
These three proposition definitions assert no theorem and provide no input
inhabitant. Milne 17.95--96 is directly affine; the general scope requires
the separately reviewed group-variety orbit argument. No use or registration
is authorized by defining these propositions.

The Frobenius law is on every affine test algebra. The proposed conclusions
are only on algebraically closed field points, with fixed-point finiteness
separate from Lang surjectivity. No carrier or character conclusion occurs.
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.FiniteModelSteinbergR11
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8

/-- Actual separated finite-type group schemes, a finite-field model,
its genuine Frobenius law, and the SAME positive-power certificate.
Reducedness and connectedness concern the literal geometric group scheme.
The domain contains no Lang, finite-fixed, or point-bijectivity premise. -/
def Domain (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G) : Prop :=
  LocallyOfFiniteType G.X.hom ∧ QuasiCompact G.X.hom ∧
  IsClosedImmersion (pullback.diagonal G.X.hom) ∧
  AlgebraicGeometry.IsReduced G.X.left ∧ ConnectedSpace G.X.left ∧
  ∃ (G0 : Grp (Over (Spec (CommRingCat.of F)))) (f0 : End G0)
    (e : (Over.pullback (Spec.map
      (CommRingCat.ofHom (algebraMap F L)))).mapGrp.obj G0 ≅ G),
    LocallyOfFiniteType G0.X.hom ∧ QuasiCompact G0.X.hom ∧
    IsClosedImmersion (pullback.diagonal G0.X.hom) ∧
    (∀ (A : CommAlgCat F)
      (x : (algSpec (CommRingCat.of F)).obj (op A) ⟶ G0.X),
      x ≫ f0.hom.hom = (algSpec (CommRingCat.of F)).map
        (CommAlgCat.ofHom (FiniteField.frobeniusAlgHom F A)).op ≫ x) ∧
    ∃ m d : ℕ, 0 < m ∧ 0 < d ∧
      sigma ^ m = e.inv ≫
        (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F L)))).mapGrp.map
          (f0 ^ d) ≫ e.hom

/-- Closed proposed Lang surjectivity statement on the actual field points.
The source orientation is obtained by substituting u = g inverse. -/
def LangStatement : Prop :=
  ∀ (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L]
    [Algebra.IsAlgebraic F L] [IsAlgClosed L]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G),
    Domain F L G sigma →
      Function.Surjective (fun g : base L ⟶ G.X => g⁻¹ * pointEnd L sigma g)

/-- Closed proposed finiteness statement for the SAME actual fixed points.
This is a separate source consequence, not inferred from Lang surjectivity. -/
def FiniteFixedStatement : Prop :=
  ∀ (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L]
    [Algebra.IsAlgebraic F L] [IsAlgClosed L]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G),
    Domain F L G sigma → Finite (fixedPoints L sigma)

end Feit.FiniteModelSteinbergR11
