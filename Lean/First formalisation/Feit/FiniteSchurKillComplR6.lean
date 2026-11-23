import Feit.FiniteJacobiTrudiR3
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.BigOperators.Ring.Multiset

/-! Actual alphabet specialization for complete symmetric and Jacobi--Trudi
polynomials. Setting variables outside an injective alphabet embedding to
zero kills exactly those monomial summands containing a discarded variable.
The determinant identity follows by mapping its entries. No Schur stability
or symmetric-function identity is supplied as a hypothesis. -/

noncomputable section
open scoped BigOperators
namespace Feit.FiniteSchurKillComplR6
open MvPolynomial FiniteJacobiTrudiR3

variable {sigma tau : Type*} [Fintype sigma] [Fintype tau]
  [DecidableEq sigma] [DecidableEq tau]
  (R : Type*) [CommRing R] (f : sigma → tau) (hf : Function.Injective f)

private theorem exists_outside (d : ℕ) (s : Sym tau d)
    (hs : s ∉ Set.range (Sym.map f : Sym sigma d → Sym tau d)) :
    ∃ i ∈ s, i ∉ Set.range f := by
  classical
  by_contra h
  push Not at h
  let t : Sym sigma d := s.attach.map (fun i => (h i.val i.property).choose)
  apply hs
  refine ⟨t, ?_⟩
  change Sym.map f (Sym.map _ s.attach) = s
  rw [Sym.map_map]
  calc
    _ = Sym.map Subtype.val s.attach := by
      apply Sym.map_congr
      intro i _
      exact (h i.val i.property).choose_spec
    _ = s := Sym.attach_map_coe s

/-- Complete homogeneous polynomials retain precisely the smaller alphabet. -/
theorem killCompl_hsymm (d : ℕ) :
    MvPolynomial.killCompl (R := R) hf (MvPolynomial.hsymm tau R d) =
      MvPolynomial.hsymm sigma R d := by
  classical
  unfold MvPolynomial.hsymm
  rw [map_sum]
  symm
  apply Fintype.sum_of_injective (Sym.map f) (Sym.map_injective hf d)
  · intro s hs
    obtain ⟨i, hi, hout⟩ := exists_outside f d s hs
    rw [← Multiset.prod_hom']
    apply Multiset.prod_eq_zero
    apply Multiset.mem_map.mpr
    refine ⟨i, hi, ?_⟩
    simp only [MvPolynomial.killCompl, MvPolynomial.aeval_X]
    rw [dif_neg hout]
  · intro s
    rw [← Multiset.prod_hom']
    change (s.val.map (X : sigma → MvPolynomial sigma R)).prod =
      ((s.val.map f).map (fun i => MvPolynomial.killCompl hf (X i))).prod
    rw [Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro i _
    exact (show MvPolynomial.killCompl (R := R) hf (MvPolynomial.X (f i)) =
        MvPolynomial.X i by
      simpa only [MvPolynomial.rename_X] using
        MvPolynomial.killCompl_rename_app hf (MvPolynomial.X i)).symm

theorem killCompl_h (d : ℤ) :
    MvPolynomial.killCompl (R := R) hf (h tau R d) = h sigma R d := by
  unfold h
  split_ifs
  · exact killCompl_hsymm R f hf _
  · exact map_zero _

theorem killCompl_jacobiTrudi {r : ℕ} (mu : Fin r → ℕ) :
    MvPolynomial.killCompl (R := R) hf (jacobiTrudi tau R mu) =
      jacobiTrudi sigma R mu := by
  unfold jacobiTrudi
  rw [AlgHom.map_det]
  congr 1
  exact funext fun i => funext fun j => killCompl_h R f hf _

theorem killCompl_schur (mu : YoungDiagram) :
    MvPolynomial.killCompl (R := R) hf (schur tau R mu) = schur sigma R mu :=
  killCompl_jacobiTrudi R f hf _

end Feit.FiniteSchurKillComplR6
