import Feit.FiniteInvolutionSeparatingWeightsR6

/-! Actual coefficient and permutation actions on the universal matrix
centralizer. Preserving the weight fibres suffices; the individual weights
need not be fixed. This is the algebraic block-preservation calculation used
for commuting field actions in typea_proper_levi.tex 50--71. No rational
descent, source-automorphism classification or Levi identification is asserted. -/

noncomputable section
open scoped Classical
namespace Feit.WeightCentralizerSemilinearR6
open Matrix GeneralLinearWeightCentralizerR6

variable (I : Type*) [Fintype I] [DecidableEq I] (w : I → ℤ)
  (A : Type*) [CommRing A]

def reindex (e : Equiv.Perm I) : MulAut (GeneralLinearGroup I A) :=
  Units.mapEquiv (Matrix.reindexRingEquiv A e).toMulEquiv

theorem reindex_entry (e : Equiv.Perm I) (g : GeneralLinearGroup I A) (i j : I) :
    (reindex I A e g).val i j=g.val (e.symm i) (e.symm j) := rfl

theorem reindex_mem (e : Equiv.Perm I)
    (hf : ∀ i j,w (e i)=w (e j) ↔ w i=w j) (g : GeneralLinearGroup I A) :
    reindex I A e g∈centralizer I w A ↔ g∈centralizer I w A := by
  constructor
  · intro hg
    apply (mem_centralizer I w A g).mpr
    intro i j hij
    have hn : w (e i)≠w (e j) := mt (hf i j).mp hij
    have he := (mem_centralizer I w A _).mp hg (e i) (e j) hn
    simpa only [reindex_entry,Equiv.symm_apply_apply] using he
  · intro hg
    apply (mem_centralizer I w A _).mpr
    intro i j hij
    have hn : w (e.symm i)≠w (e.symm j) := by
      intro he
      apply hij
      simpa only [Equiv.apply_symm_apply] using (hf (e.symm i) (e.symm j)).mpr he
    exact (mem_centralizer I w A g).mp hg _ _ hn

theorem map_mem_iff (B : Type*) [CommRing B] (f : A →+* B)
    (hf : Function.Injective f) (g : GeneralLinearGroup I A) :
    GeneralLinearGroup.map f g∈centralizer I w B ↔ g∈centralizer I w A := by
  constructor
  · intro hg
    apply (mem_centralizer I w A g).mpr
    intro i j hij
    apply hf
    rw [map_zero]
    exact (mem_centralizer I w B _).mp hg i j hij
  · intro hg
    exact (GeneralLinearWeightCentralizerR6.map I w f ⟨g,hg⟩).property

theorem semilinear_mem (e : Equiv.Perm I)
    (he : ∀ i j,w (e i)=w (e j) ↔ w i=w j)
    (f : A ≃+* A) (g : GeneralLinearGroup I A) :
    reindex I A e (GeneralLinearGroup.map f.toRingHom g)∈centralizer I w A ↔
      g∈centralizer I w A := by
  rw [reindex_mem I w A e he,map_mem_iff I w A A f.toRingHom f.injective]

theorem involution_semilinear_mem (pi tau : Equiv.Perm I)
    (hcomm : Function.Commute pi tau) (f : A ≃+* A) (g : GeneralLinearGroup I A) :
    reindex I A tau (GeneralLinearGroup.map f.toRingHom g)∈
        centralizer I (FiniteInvolutionSeparatingWeightsR6.weights I pi) A ↔
      g∈centralizer I (FiniteInvolutionSeparatingWeightsR6.weights I pi) A :=
  semilinear_mem I _ A tau
    (FiniteInvolutionSeparatingWeightsR6.fibers_commuting I pi tau hcomm) f g

end Feit.WeightCentralizerSemilinearR6
