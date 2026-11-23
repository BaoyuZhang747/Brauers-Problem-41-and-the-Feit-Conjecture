import Feit.SourceUnitaryTensorSubgroupsR7

/-! Naturality of the SAME-h source coordinates and the literal inherited
GU/SU subgroup maps. These maps retain the same original Lang matrix and
embedding over every commutative test algebra, with exact identity and
composition laws. No descent or representability premise is used. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryTensorNaturalityR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open ScalarLabelWeightedSupportR6 SourceUnitaryFixedReindexR6
open SourceUnitaryTensorGraphR7 SourceUnitaryTensorSubgroupsR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)
  (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)
  (A : Type) [CommRing A] [Algebra L A] [Algebra F A] [IsScalarTower F L A]
  (B : Type) [CommRing B] [Algebra L B] [Algebra F B] [IsScalarTower F L B]
  (f : A →ₐ[L] B)

local notation "J" => Index L (inverseFrobenius F L) d n lam

theorem mappedSolution_natural :
    GeneralLinearGroup.map f.toRingHom (mappedSolution F L d n lam hn hLang A)=
      mappedSolution F L d n lam hn hLang B := by
  apply Units.ext
  ext i j
  exact f.commutes _

theorem reindex_natural (g : GeneralLinearGroup J A) :
    reindexA F L d n lam B (GeneralLinearGroup.map f.toRingHom g)=
      GeneralLinearGroup.map f.toRingHom (reindexA F L d n lam A g) := by
  apply Units.ext
  rfl

theorem reindex_symm_natural (g : GeneralLinearGroup (Fin n) A) :
    (reindexA F L d n lam B).symm (GeneralLinearGroup.map f.toRingHom g)=
      GeneralLinearGroup.map f.toRingHom ((reindexA F L d n lam A).symm g) := by
  apply Units.ext
  rfl

theorem coordinates_natural
    (g : QuadraticSplitUnitaryCoordinatesR7.unitary (Fin n) F K hquad A) :
    coordinates F L d n lam hn hLang K hquad e B
      (QuadraticSplitUnitaryCoordinatesR7.map (Fin n) F K hquad L A B f g)=
        GeneralLinearGroup.map f.toRingHom
          (coordinates F L d n lam hn hLang K hquad e A g) := by
  rw [coordinates_apply,coordinates_apply,QuadraticSplitUnitaryCoordinatesR7.equiv_natural]
  rw [←mappedSolution_natural F L d n lam hn hLang A B f]
  rw [←map_inv,←map_mul,←map_mul,reindex_symm_natural]

theorem subgroup_map_mem
    (g : QuadraticSplitUnitaryCoordinatesR7.unitary (Fin n) F K hquad A)
    (hg : g∈subgroup F L d n lam hn hLang K hquad e z hgraph A) :
    QuadraticSplitUnitaryCoordinatesR7.map (Fin n) F K hquad L A B f g∈
      subgroup F L d n lam hn hLang K hquad e z hgraph B := by
  change coordinates F L d n lam hn hLang K hquad e B
    (QuadraticSplitUnitaryCoordinatesR7.map (Fin n) F K hquad L A B f g)∈
      GeneralLinearWeightCentralizerR6.centralizer J
        (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph) B
  rw [coordinates_natural]
  exact (GeneralLinearWeightCentralizerR6.map J
    (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph)
      f.toRingHom ⟨coordinates F L d n lam hn hLang K hquad e A g,hg⟩).property

def subgroupMap : subgroup F L d n lam hn hLang K hquad e z hgraph A →*
    subgroup F L d n lam hn hLang K hquad e z hgraph B where
  toFun g := ⟨QuadraticSplitUnitaryCoordinatesR7.map (Fin n) F K hquad L A B f g.val,
    subgroup_map_mem F L d n lam hn hLang K hquad e z hgraph A B f g.val g.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' g k := Subtype.ext (map_mul _ g.val k.val)

theorem subgroupMap_val (g : subgroup F L d n lam hn hLang K hquad e z hgraph A) :
    (subgroupMap F L d n lam hn hLang K hquad e z hgraph A B f g).val=
      QuadraticSplitUnitaryCoordinatesR7.map (Fin n) F K hquad L A B f g.val := rfl

def specialMap : specialSubgroup F L d n lam hn hLang K hquad e z hgraph A →*
    specialSubgroup F L d n lam hn hLang K hquad e z hgraph B where
  toFun g := ⟨QuadraticSplitUnitaryCoordinatesR7.specialMap (Fin n) F K hquad L A B f g.val,
    subgroup_map_mem F L d n lam hn hLang K hquad e z hgraph A B f g.val.val g.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' g k := Subtype.ext (map_mul _ g.val k.val)

theorem specialMap_val (g : specialSubgroup F L d n lam hn hLang K hquad e z hgraph A) :
    (specialMap F L d n lam hn hLang K hquad e z hgraph A B f g).val=
      QuadraticSplitUnitaryCoordinatesR7.specialMap (Fin n) F K hquad L A B f g.val := rfl

theorem subgroupMap_id (g : subgroup F L d n lam hn hLang K hquad e z hgraph A) :
    subgroupMap F L d n lam hn hLang K hquad e z hgraph A A (AlgHom.id L A) g=g := by
  apply Subtype.ext
  apply (coordinates F L d n lam hn hLang K hquad e A).injective
  exact coordinates_natural F L d n lam hn hLang K hquad e A A (AlgHom.id L A) g.val

theorem specialMap_id (g : specialSubgroup F L d n lam hn hLang K hquad e z hgraph A) :
    specialMap F L d n lam hn hLang K hquad e z hgraph A A (AlgHom.id L A) g=g := by
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun u : subgroup F L d n lam hn hLang K hquad e z hgraph A => u.val) (subgroupMap_id F L d n lam hn hLang K hquad e z hgraph A
    ⟨g.val.val,g.property⟩)

variable (C : Type) [CommRing C] [Algebra L C] [Algebra F C] [IsScalarTower F L C]
  (k : B →ₐ[L] C)

theorem subgroupMap_comp (g : subgroup F L d n lam hn hLang K hquad e z hgraph A) :
    subgroupMap F L d n lam hn hLang K hquad e z hgraph B C k
      (subgroupMap F L d n lam hn hLang K hquad e z hgraph A B f g)=
        subgroupMap F L d n lam hn hLang K hquad e z hgraph A C (k.comp f) g := by
  apply Subtype.ext
  apply (coordinates F L d n lam hn hLang K hquad e C).injective
  change coordinates F L d n lam hn hLang K hquad e C
    (QuadraticSplitUnitaryCoordinatesR7.map (Fin n) F K hquad L B C k
      (QuadraticSplitUnitaryCoordinatesR7.map (Fin n) F K hquad L A B f g.val))=
    coordinates F L d n lam hn hLang K hquad e C
      (QuadraticSplitUnitaryCoordinatesR7.map (Fin n) F K hquad L A C (k.comp f) g.val)
  rw [coordinates_natural,coordinates_natural,coordinates_natural]
  rfl

theorem specialMap_comp (g : specialSubgroup F L d n lam hn hLang K hquad e z hgraph A) :
    specialMap F L d n lam hn hLang K hquad e z hgraph B C k
      (specialMap F L d n lam hn hLang K hquad e z hgraph A B f g)=
        specialMap F L d n lam hn hLang K hquad e z hgraph A C (k.comp f) g := by
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun u : subgroup F L d n lam hn hLang K hquad e z hgraph C => u.val) (subgroupMap_comp F L d n lam hn hLang K hquad e z hgraph A B f C k
    ⟨g.val.val,g.property⟩)

end Feit.SourceUnitaryTensorNaturalityR7
