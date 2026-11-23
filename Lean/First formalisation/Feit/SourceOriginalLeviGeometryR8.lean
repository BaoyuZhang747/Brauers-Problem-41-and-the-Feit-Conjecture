import Feit.SourceLinearSpecialLeviPresentationR8
import Feit.SourceUnitaryWeightLeviPresentationR8
import Feit.SourceLinearSpecialAmbientR7
import Feit.SourceUnitaryLowerSpecialSchemeR7
import Feit.SourceUnitaryRationalProperR6
import Feit.ScalarLabelAllGraphCocharacterR6

/-! The constructed original F-Levi, its exact original finite inclusion,
and properness under the actual source orbit guards. These are transparent
conjunctions of concrete geometric statements, not an abstract IsLevi input.
The same label, Lang matrix and quadratic embedding occur throughout. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped Classical BigOperators CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceOriginalLeviGeometryR8
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelProjectiveCentralizerR6 ScalarLabelWeightedSupportR6
open WeightedScalarStabilizerR6

theorem orbit_separation (L : Type) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
    [Finite (fixedTorus phi d)] (lam : ScalarLabels L phi d n) (hn : 0<n)
    (hnot : ¬∃c:Lˣ,c∈support (weight L phi d n lam) ∧
      ∀x∈support (weight L phi d n lam),c⁻¹*x∈stabilizer (weight L phi d n lam)) :
    ∃i j:Index L phi d n lam,
      ScalarLabelOrbitWeightsR6.sourceWeights L phi d n lam i≠
        ScalarLabelOrbitWeightsR6.sourceWeights L phi d n lam j := by
  obtain ⟨c,hc⟩ := support_nonempty L phi d n lam hn
  have hnall : ¬∀x∈support (weight L phi d n lam),c⁻¹*x∈stabilizer (weight L phi d n lam) :=
    fun hall=>hnot ⟨c,hc,hall⟩
  obtain ⟨y,hy⟩ := not_forall.mp hnall
  obtain ⟨hy,hcy⟩ := Classical.not_imp.mp hy
  exact ScalarLabelOrbitWeightsR6.sourceWeights_ne_pair L phi d n lam c y hc hy hcy

namespace Linear
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
  (w : Index L (scalarFrobenius F L) d n lam → ℤ)

def Proper : Prop :=
  SourceLinearRationalWeightSubgroupR6.rationalM F L d n lam hn hLang w < ⊤ ∧ ¬IsIso (MatrixSubalgebraSpecialAmbientSchemeR7.ambientInclusion F (Fin n) (SourceLinearRationalAlgebraR7.algebra F L d n lam hn hLang w)).hom.hom

def Geometry : Prop :=
  Nonempty (ClassicalSpecialLinearLeviPresentationR7.Presentation F L (Fin n)
    (SourceLinearRationalAlgebraR7.standardWeights F L d n lam w) (MatrixSubalgebraSpecialSchemeR7.specialGroup F (Fin n) (SourceLinearRationalAlgebraR7.algebra F L d n lam hn hLang w)) (SpecialLinearCentralizerSchemeR6.specialGroup F (Fin n) (fun _=>0)) (MatrixSubalgebraSpecialAmbientSchemeR7.ambientInclusion F (Fin n) (SourceLinearRationalAlgebraR7.algebra F L d n lam hn hLang w))) ∧
  (∀f : (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F F)) ⟶ (MatrixSubalgebraSpecialSchemeR7.specialGroup F (Fin n) (SourceLinearRationalAlgebraR7.algebra F L d n lam hn hLang w)).X,
    SpecialLinearAmbientSchemeR6.ambientPointEquiv F (Fin n) (CommAlgCat.of F F)
      (f ≫ (MatrixSubalgebraSpecialAmbientSchemeR7.ambientInclusion F (Fin n) (SourceLinearRationalAlgebraR7.algebra F L d n lam hn hLang w)).hom.hom)=(SourceLinearSpecialGroupR7.originalPointEquiv F L d n lam hn hLang w f).val) ∧
  IsClosedImmersion (MatrixSubalgebraSpecialAmbientSchemeR7.ambientInclusion F (Fin n) (SourceLinearRationalAlgebraR7.algebra F L d n lam hn hLang w)).hom.hom.left ∧
  (∀i j,w i≠w j → Proper F L d n lam hn hLang w)

variable (hDescent :
  AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement F L (Fin n))

include hDescent in
theorem geometry 
    (hw : ∀i j,w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
      w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔ w i=w j)
    (hbalanced : ∑i,w i=0) : Geometry F L d n lam hn hLang w := by
  refine ⟨⟨?_⟩,?_,?_,?_⟩
  · exact SourceLinearSpecialLeviPresentationR8.presentation F L d n lam hn hLang hDescent w hw hbalanced
  · exact SourceLinearSpecialAmbientR7.original_inclusion_point F L d n lam hn hLang w
  · exact SourceLinearSpecialAmbientR7.original_inclusion_isClosedImmersion F L d n lam hn hLang w
  · intro i j hij
    exact ⟨SourceLinearRationalWeightSubgroupR6.rationalM_proper F L d n lam hn hLang w i j hij,
      SourceLinearSpecialAmbientR7.original_inclusion_not_isIso F L d n lam hn hLang w i j hij⟩

local notation "W₀" => ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam

/-- Both source branches retain their actual F-groups and original finite M.
Properness uses exactly the original non-single-orbit or moved-graph guards. -/
def LabelGeometry : Prop :=
  Geometry F L d n lam hn hLang W₀ ∧
  ((¬∃c:Lˣ,c∈support (weight L (scalarFrobenius F L) d n lam) ∧
    ∀x∈support (weight L (scalarFrobenius F L) d n lam),
      c⁻¹*x∈stabilizer (weight L (scalarFrobenius F L) d n lam)) → Proper F L d n lam hn hLang W₀) ∧
  ∀(z:fixedTorus (scalarFrobenius F L) 1)
    (hgraph:∀x,weight L (scalarFrobenius F L) d n lam (z.val*x⁻¹)=weight L (scalarFrobenius F L) d n lam x),
    Geometry F L d n lam hn hLang (ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph) ∧
    ∀a:Lˣ,weight L (scalarFrobenius F L) d n lam a≠0 →
      a⁻¹*(z.val*a⁻¹)∉stabilizer (weight L (scalarFrobenius F L) d n lam) →
      Proper F L d n lam hn hLang (ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph)

include hDescent in
theorem label_geometry  : LabelGeometry F L d n lam hn hLang := by
  have h₀ := geometry F L d n lam hn hLang W₀ hDescent 
    (SourceLinearCentralizerLangR7.orbit_fibers F L d n lam)
    (ScalarLabelOrbitWeightsR6.sourceWeights_sum L (scalarFrobenius F L) d n lam)
  refine ⟨h₀,?_,?_⟩
  · intro hnot
    obtain ⟨i,j,hij⟩ := orbit_separation L (scalarFrobenius F L) d n lam hn hnot
    exact h₀.2.2.2 i j hij
  · intro z hgraph
    have h₁ := geometry F L d n lam hn hLang
      (ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph)
      hDescent  (SourceLinearCentralizerLangR7.graph_fibers F L d n lam z.val hgraph)
      (ScalarLabelAllGraphWeightsR6.sourceWeights_sum L (scalarFrobenius F L) d n lam z.val hgraph)
    refine ⟨h₁,?_⟩
    intro a ha hne
    obtain ⟨i,j,hij⟩ := ScalarLabelAllGraphCocharacterR6.sourceWeights_ne_pair
      L (scalarFrobenius F L) d n lam z.val hgraph a ha hne
    exact h₁.2.2.2 i j hij

end Linear
namespace Unitary
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)
  (w : Index L (inverseFrobenius F L) d n lam → ℤ)

def Proper : Prop :=
  SourceUnitaryRationalSubgroupR6.rationalM F L d n lam hn hLang K hquad e w < ⊤ ∧ ¬IsIso (QuadraticUnitarySubalgebraSpecialInclusionR7.inclusion (Fin n) F K hquad (SourceUnitaryRationalAlgebraR7.algebra F L d n lam hn hLang K e w)).hom.hom

def Geometry : Prop :=
  Nonempty (ClassicalSpecialLinearLeviPresentationR7.Presentation F L (Fin n)
    (SourceUnitaryRationalAlgebraR7.standardWeights F L d n lam w) (QuadraticUnitarySubalgebraSpecialSchemeR7.group (Fin n) F K hquad (SourceUnitaryRationalAlgebraR7.algebra F L d n lam hn hLang K e w)) (QuadraticSpecialUnitaryAffineR7.group (Fin n) F K hquad) (QuadraticUnitarySubalgebraSpecialInclusionR7.inclusion (Fin n) F K hquad (SourceUnitaryRationalAlgebraR7.algebra F L d n lam hn hLang K e w))) ∧
  (∀f : (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F F)) ⟶ (QuadraticUnitarySubalgebraSpecialSchemeR7.group (Fin n) F K hquad (SourceUnitaryRationalAlgebraR7.algebra F L d n lam hn hLang K e w)).X,
    (SourceUnitaryWeightLeviPresentationR8.originalPointEquiv F L d n lam hn hLang K hquad e w f).val=
      (QuadraticUnitaryOriginalEquivalenceR7.equivSU F K hquad n).symm
        (QuadraticSpecialUnitaryAffineR7.pointEquiv (Fin n) F K hquad (CommAlgCat.of F F)
          (f ≫ (QuadraticUnitarySubalgebraSpecialInclusionR7.inclusion (Fin n) F K hquad (SourceUnitaryRationalAlgebraR7.algebra F L d n lam hn hLang K e w)).hom.hom))) ∧
  IsClosedImmersion (QuadraticUnitarySubalgebraSpecialInclusionR7.inclusion (Fin n) F K hquad (SourceUnitaryRationalAlgebraR7.algebra F L d n lam hn hLang K e w)).hom.hom.left ∧
  (∀i j,w i≠w j → Proper F L d n lam hn hLang K hquad e w)

variable (hDescent :
  letI : Algebra K L := e.toRingHom.toAlgebra
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement K L (Fin n))

include hDescent in
theorem geometry (hn3 : 3≤n)
    (hw : ∀i j,w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
      w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔ w i=w j)
    (hbalanced : ∑i,w i=0) : Geometry F L d n lam hn hLang K hquad e w := by
  refine ⟨⟨?_⟩,?_,?_,?_⟩
  · exact SourceUnitaryWeightLeviPresentationR8.presentation F L d n lam hn hLang K hquad e w hw hDescent hbalanced
  · exact SourceUnitaryWeightLeviPresentationR8.original_inclusion_point F L d n lam hn hLang K hquad e w
  · exact QuadraticUnitarySubalgebraSpecialInclusionR7.inclusion_isClosedImmersion
      (Fin n) F K hquad (SourceUnitaryRationalAlgebraR7.algebra F L d n lam hn hLang K e w)
  · intro i j hij
    exact ⟨SourceUnitaryRationalProperR6.rationalM_proper F L d n lam hn hLang K hquad e w hn3 i j hij,
      SourceUnitaryLowerSpecialSchemeR7.inclusion_not_isIso F L d n lam hn hLang K hquad e w hn3 i j hij⟩

local notation "W₀" => ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam

/-- Both source branches retain their actual F-groups and original finite M.
Properness uses exactly the original non-single-orbit or moved-graph guards. -/
def LabelGeometry : Prop :=
  Geometry F L d n lam hn hLang K hquad e W₀ ∧
  ((¬∃c:Lˣ,c∈support (weight L (inverseFrobenius F L) d n lam) ∧
    ∀x∈support (weight L (inverseFrobenius F L) d n lam),
      c⁻¹*x∈stabilizer (weight L (inverseFrobenius F L) d n lam)) → Proper F L d n lam hn hLang K hquad e W₀) ∧
  ∀(z:fixedTorus (inverseFrobenius F L) 1)
    (hgraph:∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x),
    Geometry F L d n lam hn hLang K hquad e (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph) ∧
    ∀a:Lˣ,weight L (inverseFrobenius F L) d n lam a≠0 →
      a⁻¹*(z.val*a⁻¹)∉stabilizer (weight L (inverseFrobenius F L) d n lam) →
      Proper F L d n lam hn hLang K hquad e (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph)

include hDescent in
theorem label_geometry (hn3 : 3≤n) : LabelGeometry F L d n lam hn hLang K hquad e := by
  have h₀ := geometry F L d n lam hn hLang K hquad e W₀ hDescent hn3
    (SourceUnitaryCentralizerLangR7.orbit_fibers F L d n lam)
    (ScalarLabelOrbitWeightsR6.sourceWeights_sum L (inverseFrobenius F L) d n lam)
  refine ⟨h₀,?_,?_⟩
  · intro hnot
    obtain ⟨i,j,hij⟩ := orbit_separation L (inverseFrobenius F L) d n lam hn hnot
    exact h₀.2.2.2 i j hij
  · intro z hgraph
    have h₁ := geometry F L d n lam hn hLang K hquad e
      (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph)
      hDescent hn3 (SourceUnitaryCentralizerLangR7.graph_fibers F L d n lam z.val hgraph)
      (ScalarLabelAllGraphWeightsR6.sourceWeights_sum L (inverseFrobenius F L) d n lam z.val hgraph)
    refine ⟨h₁,?_⟩
    intro a ha hne
    obtain ⟨i,j,hij⟩ := ScalarLabelAllGraphCocharacterR6.sourceWeights_ne_pair
      L (inverseFrobenius F L) d n lam z.val hgraph a ha hne
    exact h₁.2.2.2 i j hij

end Unitary
end Feit.SourceOriginalLeviGeometryR8
