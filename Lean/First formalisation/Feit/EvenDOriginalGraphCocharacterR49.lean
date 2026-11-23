import Feit.EvenDOriginalCocharacterLeviR49

/-! The SAME eigenlabels construct an algebraic cocharacter that is zero on
the entire 1-eigenvalue block. It is fixed by the original graph sign change
on a coordinate from that block, and has exactly the original zero roots.
The actual rational torus, its root-coordinate identification, graph action
and universal parabolic/cocharacter functoriality remain precise inputs.
No graph-stable parabolic or final matched conclusion is assumed here. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalGraphCocharacterR49
open EvenDOriginalCocharacterLeviR49

def signChange {I : Type*} [DecidableEq I] (i0 : I) (w : I → ℤ) : I → ℤ :=
  fun i => if i=i0 then -w i else w i

theorem original_graph_fixed_cocharacter
    {K Y I : Type*} [Field K] [CharP K 2] [Fintype Y] [DecidableEq Y]
    [DecidableEq I]
    (eigenvalue : Y → Kˣ) (hinj : Function.Injective eigenvalue)
    (pi : Equiv.Perm Y) (hinverse : ∀ y, eigenvalue (pi y)=(eigenvalue y)⁻¹)
    (hnontrivial : ∃ y, eigenvalue y≠1) (coordinate : I → Y)
    (hsupport : ∀ y, ∃ i, coordinate i=y ∨ coordinate i=pi y)
    (lattice : AddSubgroup (I → ℤ))
    (hrealize : ∀ w : I → ℤ, ∃ d : ℤ, 0<d ∧ (fun i => d*w i)∈lattice)
    (i0 : I) (hi0 : eigenvalue (coordinate i0)=1) :
    ∃ mu : lattice, mu.val≠0 ∧
      (∀ i, mu.val i=0 ↔ eigenvalue (coordinate i)=1) ∧
      (∀ a : RootPair I, pairing mu.val a=0 ↔
        rootValue (eigenvalue ∘ coordinate) a=1) ∧
      signChange i0 mu.val=mu.val := by
  obtain ⟨v,hreverse,hzero,hminus,hplus,_⟩ :=
    EvenDOriginalEigenWeightsR49.original_eigenvalue_weights
      eigenvalue hinj pi hinverse hnontrivial
  let w : I → ℤ := fun i => v (coordinate i)
  obtain ⟨d,hd,hmem⟩ := hrealize w
  let mu : lattice := ⟨fun i => d*w i,hmem⟩
  have hd0 : d≠0 := ne_of_gt hd
  have hzeroMu (i : I) : mu.val i=0 ↔ eigenvalue (coordinate i)=1 := by
    change d*v (coordinate i)=0 ↔ _
    rw [mul_eq_zero,or_iff_right hd0]
    exact hzero (coordinate i)
  have hscale (a : RootPair I) : pairing mu.val a=d*pairing w a := by
    rcases a with ⟨⟨⟨i,j⟩,hij⟩,b⟩
    cases b <;> simp only [pairing,mu,Bool.false_eq_true,if_false,if_true] <;> ring
  refine ⟨mu,?_,hzeroMu,?_,?_⟩
  · intro hm
    obtain ⟨y,hy⟩ := hnontrivial
    obtain ⟨i,hi⟩ := hsupport y
    have he : eigenvalue (coordinate i)=1 := (hzeroMu i).mp (by rw [hm];rfl)
    rcases hi with hi | hi
    · exact hy (by simpa only [hi] using he)
    · rw [hi,hinverse,inv_eq_one] at he
      exact hy he
  · intro a
    rw [hscale,mul_eq_zero,or_iff_right hd0]
    rcases a with ⟨⟨⟨i,j⟩,hij⟩,b⟩
    cases b
    · simpa only [pairing,rootValue,w,Bool.false_eq_true,if_false,
        Function.comp_apply,div_eq_one] using hminus (coordinate i) (coordinate j)
    · simpa only [pairing,rootValue,w,if_true,Function.comp_apply]
        using hplus (coordinate i) (coordinate j)
  · funext i
    by_cases hi : i=i0
    · subst i
      simp only [signChange,if_pos rfl,(hzeroMu i0).mpr hi0,neg_zero,ite_self]
    · simp only [signChange,if_neg hi]

#check signChange
#check original_graph_fixed_cocharacter
end Feit.EvenDOriginalGraphCocharacterR49
