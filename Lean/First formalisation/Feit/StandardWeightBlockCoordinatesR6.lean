import Feit.WeightCentralizerReindexR6

/-! The standard blocks have their actual dimensions, determined by the
original weight fibers. A chosen enumeration within each fiber simultaneously
reindexes rows and columns, without changing the weight or the determinant.
All equivalences are natural in every commutative coefficient ring. -/

noncomputable section
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace Feit.StandardWeightBlockCoordinatesR6
open Matrix WeightedZeroGradeBlocksR3 GeneralLinearWeightCentralizerR6
open SpecialLinearWeightBlocksR6 WeightCentralizerReindexR6

variable (I : Type*) [Fintype I] [DecidableEq I] (w : I → ℤ)

abbrev blockDimension (a : Weight w) : ℕ := Fintype.card (Fiber w a)
abbrev BlockIndex := Σ a : Weight w, Fin (blockDimension I w a)

def blockIndexEquiv : I ≃ BlockIndex I w :=
  (indexEquiv w).symm.trans (Equiv.sigmaCongrRight (fun a => Fintype.equivFin (Fiber w a)))

def standardWeights (i : BlockIndex I w) : ℤ := i.1.val

theorem standardWeights_index (i : I) : standardWeights I w (blockIndexEquiv I w i)=w i := rfl

theorem blockIndexEquiv_symm (a : Weight w) (i : Fin (blockDimension I w a)) :
    (blockIndexEquiv I w).symm ⟨a,i⟩=((Fintype.equivFin (Fiber w a)).symm i).val := rfl

theorem blockDimension_pos (a : Weight w) : 0<blockDimension I w a := by
  obtain ⟨i,hi⟩ := a.property
  exact Fintype.card_pos_iff.mpr ⟨⟨i,hi⟩⟩

theorem blockIndex_card : Fintype.card (BlockIndex I w)=Fintype.card I :=
  Fintype.card_congr (blockIndexEquiv I w).symm

variable (A : Type*) [CommRing A]

def linearBlockEquiv : centralizer I w A ≃*
    centralizer (BlockIndex I w) (standardWeights I w) A :=
  WeightCentralizerReindexR6.centralizerEquiv (blockIndexEquiv I w) w (standardWeights I w)
    (standardWeights_index I w) A

def specialBlockEquiv : specialCentralizer I w A ≃*
    specialCentralizer (BlockIndex I w) (standardWeights I w) A :=
  WeightCentralizerReindexR6.specialCentralizerEquiv (blockIndexEquiv I w) w (standardWeights I w)
    (standardWeights_index I w) A

theorem linearBlockEquiv_entry (g : centralizer I w A) (a b : Weight w)
    (i : Fin (blockDimension I w a)) (j : Fin (blockDimension I w b)) :
    (linearBlockEquiv I w A g).val.val ⟨a,i⟩ ⟨b,j⟩=
      g.val.val ((Fintype.equivFin (Fiber w a)).symm i).val
        ((Fintype.equivFin (Fiber w b)).symm j).val := rfl

theorem specialBlockEquiv_entry (g : specialCentralizer I w A) (a b : Weight w)
    (i : Fin (blockDimension I w a)) (j : Fin (blockDimension I w b)) :
    (specialBlockEquiv I w A g).val.val ⟨a,i⟩ ⟨b,j⟩=
      g.val.val ((Fintype.equivFin (Fiber w a)).symm i).val
        ((Fintype.equivFin (Fiber w b)).symm j).val := rfl

theorem mem_standard_linear (g : GeneralLinearGroup (BlockIndex I w) A) :
    g∈centralizer (BlockIndex I w) (standardWeights I w) A ↔
      ∀ (a b : Weight w) (i : Fin (blockDimension I w a))
        (j : Fin (blockDimension I w b)),a≠b → g.val ⟨a,i⟩ ⟨b,j⟩=0 := by
  rw [mem_centralizer]
  constructor
  · intro h a b i j hab
    exact h ⟨a,i⟩ ⟨b,j⟩ (fun he => hab (Subtype.ext he))
  · rintro h ⟨a,i⟩ ⟨b,j⟩ hab
    apply h a b i j
    intro he
    exact hab (congrArg Subtype.val he)

theorem mem_standard_special (g : SpecialLinearGroup (BlockIndex I w) A) :
    g∈specialCentralizer (BlockIndex I w) (standardWeights I w) A ↔
      ∀ (a b : Weight w) (i : Fin (blockDimension I w a))
        (j : Fin (blockDimension I w b)),a≠b → g.val ⟨a,i⟩ ⟨b,j⟩=0 :=
  mem_standard_linear I w A (SpecialLinearGroup.toGL g)

theorem coordinates_standard :
    linearEquiv (blockIndexEquiv I w) (LaurentPolynomial A) (coordinates I w A)=
      coordinates (BlockIndex I w) (standardWeights I w) A :=
  coordinates_reindex (blockIndexEquiv I w) w (standardWeights I w) (standardWeights_index I w) A

variable {A} {B : Type*} [CommRing B]

theorem linearBlockEquiv_natural (f : A →+* B) (g : centralizer I w A) :
    linearBlockEquiv I w B (GeneralLinearWeightCentralizerR6.map I w f g)=
      GeneralLinearWeightCentralizerR6.map (BlockIndex I w) (standardWeights I w) f
        (linearBlockEquiv I w A g) :=
  centralizerEquiv_natural (blockIndexEquiv I w) w (standardWeights I w) (standardWeights_index I w) f g

theorem specialBlockEquiv_natural (f : A →+* B) (g : specialCentralizer I w A) :
    specialBlockEquiv I w B (specialMap I w f g)=
      specialMap (BlockIndex I w) (standardWeights I w) f (specialBlockEquiv I w A g) :=
  specialCentralizerEquiv_natural (blockIndexEquiv I w) w (standardWeights I w)
    (standardWeights_index I w) f g

end Feit.StandardWeightBlockCoordinatesR6
