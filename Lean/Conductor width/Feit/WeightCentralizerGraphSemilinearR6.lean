import Feit.WeightCentralizerSemilinearR6
import Feit.SpecialLinearCorrectedGraphR6

/-! Literal inverse-transpose and coefficient/reindex graph maps preserve
the actual universal Laurent-cocharacter centralizers in GL and SL.
Only equality of weight fibres must be preserved; numerical weight
reversal is not required. The statements hold over every commutative
coefficient ring, including rings with nilpotents and the empty index.
No rational descent, source covariance or group-classification input. -/

noncomputable section
namespace Feit.WeightCentralizerGraphSemilinearR6
open Matrix GeneralLinearWeightCentralizerR6 SpecialLinearWeightBlocksR6

variable (I : Type*) [Fintype I] [DecidableEq I] (w : I → ℤ)
  (A : Type*) [CommRing A]

theorem inverseTranspose_mem (g : GeneralLinearGroup I A) :
    GeneralLinearCorrectedGraphR6.inverseTranspose I A g ∈ centralizer I w A ↔
      g ∈ centralizer I w A := by
  constructor
  · intro hg
    apply (centralizer I w A).inv_mem_iff.mp
    apply (mem_centralizer I w A g⁻¹).mpr
    intro i j hij
    exact (mem_centralizer I w A _).mp hg j i (Ne.symm hij)
  · intro hg
    apply (mem_centralizer I w A _).mpr
    intro i j hij
    exact (mem_centralizer I w A g⁻¹).mp ((centralizer I w A).inv_mem hg)
      j i (Ne.symm hij)

theorem corrected_mem (e : Equiv.Perm I)
    (he : ∀ i j, w (e i) = w (e j) ↔ w i = w j)
    (g : GeneralLinearGroup I A) :
    GeneralLinearCorrectedGraphR6.corrected I A e g ∈ centralizer I w A ↔
      g ∈ centralizer I w A := by
  change WeightCentralizerSemilinearR6.reindex I A e
    (GeneralLinearCorrectedGraphR6.inverseTranspose I A g) ∈ centralizer I w A ↔ _
  rw [WeightCentralizerSemilinearR6.reindex_mem I w A e he,
    inverseTranspose_mem I w A]

theorem graph_semilinear_mem (e : Equiv.Perm I)
    (he : ∀ i j, w (e i) = w (e j) ↔ w i = w j)
    (f : A ≃+* A) (g : GeneralLinearGroup I A) :
    GeneralLinearCorrectedGraphR6.corrected I A e
      (GeneralLinearGroup.map f.toRingHom g) ∈ centralizer I w A ↔
        g ∈ centralizer I w A := by
  rw [corrected_mem I w A e he,
    WeightCentralizerSemilinearR6.map_mem_iff I w A A f.toRingHom f.injective]

theorem special_inverseTranspose_mem (g : SpecialLinearGroup I A) :
    SpecialLinearCorrectedGraphR6.inverseTranspose I A g ∈ specialCentralizer I w A ↔
      g ∈ specialCentralizer I w A := by
  change SpecialLinearGroup.toGL
    (SpecialLinearCorrectedGraphR6.inverseTransposeValue I A g) ∈ centralizer I w A ↔ _
  rw [SpecialLinearCorrectedGraphR6.inverseTransposeValue_toGL]
  exact inverseTranspose_mem I w A (SpecialLinearGroup.toGL g)

theorem special_corrected_mem (e : Equiv.Perm I)
    (he : ∀ i j, w (e i) = w (e j) ↔ w i = w j)
    (g : SpecialLinearGroup I A) :
    SpecialLinearCorrectedGraphR6.corrected I A e g ∈ specialCentralizer I w A ↔
      g ∈ specialCentralizer I w A := by
  change SpecialLinearGroup.toGL (SpecialLinearCorrectedGraphR6.corrected I A e g) ∈
    centralizer I w A ↔ _
  rw [SpecialLinearCorrectedGraphR6.corrected_toGL]
  exact corrected_mem I w A e he (SpecialLinearGroup.toGL g)

theorem special_map_mem_iff (B : Type*) [CommRing B] (f : A →+* B)
    (hf : Function.Injective f) (g : SpecialLinearGroup I A) :
    SpecialLinearGroup.map f g ∈ specialCentralizer I w B ↔
      g ∈ specialCentralizer I w A := by
  constructor
  · intro hg
    apply (mem_specialCentralizer I w A g).mpr
    intro i j hij
    apply hf
    rw [map_zero]
    exact (mem_specialCentralizer I w B _).mp hg i j hij
  · intro hg
    apply (mem_specialCentralizer I w B _).mpr
    intro i j hij
    change f (g.val i j) = 0
    rw [(mem_specialCentralizer I w A g).mp hg i j hij, map_zero]

theorem special_graph_semilinear_mem (e : Equiv.Perm I)
    (he : ∀ i j, w (e i) = w (e j) ↔ w i = w j)
    (f : A ≃+* A) (g : SpecialLinearGroup I A) :
    SpecialLinearCorrectedGraphR6.corrected I A e
      (SpecialLinearGroup.map f.toRingHom g) ∈ specialCentralizer I w A ↔
        g ∈ specialCentralizer I w A := by
  rw [special_corrected_mem I w A e he,
    special_map_mem_iff I w A A f.toRingHom f.injective]

theorem involution_graph_semilinear_mem (pi tau : Equiv.Perm I)
    (hcomm : Function.Commute pi tau) (f : A ≃+* A) (g : GeneralLinearGroup I A) :
    GeneralLinearCorrectedGraphR6.corrected I A tau (GeneralLinearGroup.map f.toRingHom g) ∈
      centralizer I (FiniteInvolutionSeparatingWeightsR6.weights I pi) A ↔
        g ∈ centralizer I (FiniteInvolutionSeparatingWeightsR6.weights I pi) A :=
  graph_semilinear_mem I _ A tau
    (FiniteInvolutionSeparatingWeightsR6.fibers_commuting I pi tau hcomm) f g

theorem special_involution_graph_semilinear_mem (pi tau : Equiv.Perm I)
    (hcomm : Function.Commute pi tau) (f : A ≃+* A) (g : SpecialLinearGroup I A) :
    SpecialLinearCorrectedGraphR6.corrected I A tau (SpecialLinearGroup.map f.toRingHom g) ∈
      specialCentralizer I (FiniteInvolutionSeparatingWeightsR6.weights I pi) A ↔
        g ∈ specialCentralizer I (FiniteInvolutionSeparatingWeightsR6.weights I pi) A :=
  special_graph_semilinear_mem I _ A tau
    (FiniteInvolutionSeparatingWeightsR6.fibers_commuting I pi tau hcomm) f g

end Feit.WeightCentralizerGraphSemilinearR6
