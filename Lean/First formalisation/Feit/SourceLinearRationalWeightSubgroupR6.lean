import Feit.SourceLinearRationalProperR6

/-! Actual rational GL/SL subgroups for an arbitrary integer weight on the
original scalar-label index. Both images use the SAME previously constructed
Lang solution. Literal membership, the determinant-one preimage, and finite
properness are derived; the latter uses the actual SL commutant and a block
projector. No weight-stability or finite-point density premise is needed for
these group statements. Source specializations prove Frobenius stability. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearRationalWeightSubgroupR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 ScalarLabelProjectiveCentralizerR6
open SourceLinearFrobeniusCentralizerR6 LangFixedTransporterR3
open FiniteClassicalLangStatementR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n)
  (hn : 0<n) (hLang : LinearStatement F L)
  (w : Index L (scalarFrobenius F L) d n lam → ℤ)

def sourceSubgroup : Subgroup (fixedSubgroup (corrected F L d n lam)) :=
  (GeneralLinearWeightCentralizerR6.centralizer _ w L).comap
    (fixedSubgroup (corrected F L d n lam)).subtype

def sourceSpecialSubgroup : Subgroup (SourceLinearLangCoordinatesR6.sourceSpecial F L d n lam) :=
  (sourceSubgroup F L d n lam w).comap
    (SourceLinearLangCoordinatesR6.toSourceFixed F L d n lam)

def rationalL : Subgroup (GeneralLinearGroup (Fin n) F) :=
  (sourceSubgroup F L d n lam w).map
    (SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang).toMonoidHom

def rationalM : Subgroup (SpecialLinearGroup (Fin n) F) :=
  (sourceSpecialSubgroup F L d n lam w).map
    (SourceLinearLangChoiceR6.specialToStandard F L d n lam hn hLang).toMonoidHom

theorem mem_rationalL (g : GeneralLinearGroup (Fin n) F) :
    g∈rationalL F L d n lam hn hLang w ↔
      SourceLinearRationalCentralizerR6.pullback F L d n lam hn hLang g∈
        GeneralLinearWeightCentralizerR6.centralizer _ w L :=
  SubgroupCoordinateSquareR6.mem_image
    (SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang)
    (sourceSubgroup F L d n lam w) g

theorem mem_rationalL_matrix (g : GeneralLinearGroup (Fin n) F) :
    g∈rationalL F L d n lam hn hLang w ↔
      ∀ i j,w i≠w j →
        (SourceLinearRationalCentralizerR6.pullback F L d n lam hn hLang g).val i j=0 := by
  rw [mem_rationalL,GeneralLinearWeightCentralizerR6.mem_centralizer]

theorem rationalM_eq_comap :
    rationalM F L d n lam hn hLang w =
      (rationalL F L d n lam hn hLang w).comap SpecialLinearGroup.toGL :=
  SubgroupCoordinateSquareR6.image_comap
    (SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang)
    (sourceSubgroup F L d n lam w)
    (SourceLinearLangChoiceR6.specialToStandard F L d n lam hn hLang)
    (SourceLinearLangCoordinatesR6.toSourceFixed F L d n lam) SpecialLinearGroup.toGL
    (fun g => (SourceLinearLangChoiceR6.specialToStandard_inclusion F L d n lam hn hLang g).symm)

theorem mem_rationalM (g : SpecialLinearGroup (Fin n) F) :
    g∈rationalM F L d n lam hn hLang w ↔
      SpecialLinearGroup.toGL g∈rationalL F L d n lam hn hLang w := by
  rw [rationalM_eq_comap]
  rfl

theorem rationalM_eq_weight_comap :
    rationalM F L d n lam hn hLang w =
      (GeneralLinearWeightCentralizerR6.centralizer _ w L).comap
        (SourceLinearRationalProperR6.specialRepresentation F L d n lam hn hLang) := by
  ext g
  rw [mem_rationalM,mem_rationalL]
  rfl

theorem rationalM_proper (i j : Index L (scalarFrobenius F L) d n lam) (hij : w i≠w j) :
    rationalM F L d n lam hn hLang w < ⊤ := by
  rw [rationalM_eq_weight_comap]
  exact BlockProjectorCommutantR6.centralizer_preimage_proper _ L w
    (SourceLinearRationalProperR6.specialRepresentation F L d n lam hn hLang)
    (SourceLinearRationalProperR6.specialRepresentation_commutant F L d n lam hn hLang) i j hij

theorem rationalL_proper (i j : Index L (scalarFrobenius F L) d n lam) (hij : w i≠w j) :
    rationalL F L d n lam hn hLang w < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro htop
  apply (ne_of_lt (rationalM_proper F L d n lam hn hLang w i j hij))
  rw [rationalM_eq_comap,htop,Subgroup.comap_top]

end Feit.SourceLinearRationalWeightSubgroupR6
