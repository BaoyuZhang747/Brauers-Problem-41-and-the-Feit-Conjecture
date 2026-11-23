import Feit.SpecialLinearPolynomialActionsR8
import Feit.SpecialLinearStrictEntriesR6

/-! Literal polynomial words restrict from one independently specified strict
weighted subgroup to its signed and permuted flag. No equality with a
schematic image, or stability of the original ordered flag, is assumed. -/
noncomputable section
open Matrix
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearStrictPolynomialR8
open SpecialLinearWeightedTriangularR6 SpecialLinearStrictEntriesR6
universe u
variable (I : Type u) [Fintype I] [DecidableEq I]

def underlying (w : I → ℤ) (A : Type u) [CommRing A] :
    strictKernel I w A →* SpecialLinearGroup I A :=
  (specialTriangularGroup I w A).subtype.comp (strictKernel I w A).subtype

theorem underlying_injective (w : I → ℤ) (A : Type u) [CommRing A] :
    Function.Injective (underlying I w A) := by
  intro g h he
  exact Subtype.ext (Subtype.ext he)

def ofEntries (w : I → ℤ) (A : Type u) [CommRing A] (g : SpecialLinearGroup I A)
    (hg : ∀ i j,w i≤w j → g.val i j=(1 : Matrix I I A) i j) : strictKernel I w A :=
  ⟨⟨g,(mem_specialTriangularGroup I w A g).mpr (by
    intro i j hij
    have hne : i≠j := fun h=>(ne_of_lt hij) (congrArg w h)
    simpa only [Matrix.one_apply,if_neg hne] using hg i j (le_of_lt hij))⟩,by
    apply Subtype.ext
    apply Subtype.ext
    ext i j
    change (if w i=w j then g.val i j else 0)=(1 : Matrix I I A) i j
    by_cases hij:w i=w j
    · simp only [if_pos hij]
      exact hg i j (le_of_eq hij)
    · have hne : i≠j := fun h=>hij (congrArg w h)
      simp only [if_neg hij,Matrix.one_apply,if_neg hne]⟩

def graph (w : I → ℤ) (A : Type u) [CommRing A] :
    strictKernel I w A →* strictKernel I (fun i=>-w i) A where
  toFun g := ofEntries I (fun i=>-w i) A
    (SpecialLinearCorrectedGraphR6.inverseTranspose I A (underlying I w A g)) (by
      intro i j hij
      change (g⁻¹).val.val.val j i=(1 : Matrix I I A) i j
      have hh := kernel_entry I w A (g⁻¹) j i (neg_le_neg_iff.mp hij)
      simpa only [Matrix.one_apply,eq_comm] using hh)
  map_one' := by
    apply underlying_injective I (fun i=>-w i) A
    change SpecialLinearCorrectedGraphR6.inverseTranspose I A (underlying I w A 1)=1
    rw [map_one,map_one]
  map_mul' g h := by
    apply underlying_injective I (fun i=>-w i) A
    change SpecialLinearCorrectedGraphR6.inverseTranspose I A (underlying I w A (g*h))=
      SpecialLinearCorrectedGraphR6.inverseTranspose I A (underlying I w A g)*
        SpecialLinearCorrectedGraphR6.inverseTranspose I A (underlying I w A h)
    rw [map_mul,map_mul]

def reindex (w : I → ℤ) (e : Equiv.Perm I) (A : Type u) [CommRing A] :
    strictKernel I w A →* strictKernel I (fun i=>w (e.symm i)) A where
  toFun g := ofEntries I (fun i=>w (e.symm i)) A
    (SpecialLinearCorrectedGraphR6.reindex I A e (underlying I w A g)) (by
      intro i j hij
      change g.val.val.val (e.symm i) (e.symm j)=(1 : Matrix I I A) i j
      have hh := kernel_entry I w A g (e.symm i) (e.symm j) hij
      simpa only [Matrix.one_apply,Equiv.apply_eq_iff_eq] using hh)
  map_one' := by
    apply underlying_injective I (fun i=>w (e.symm i)) A
    change SpecialLinearCorrectedGraphR6.reindex I A e (underlying I w A 1)=1
    rw [map_one,map_one]
  map_mul' g h := by
    apply underlying_injective I (fun i=>w (e.symm i)) A
    change SpecialLinearCorrectedGraphR6.reindex I A e (underlying I w A (g*h))=
      SpecialLinearCorrectedGraphR6.reindex I A e (underlying I w A g)*
        SpecialLinearCorrectedGraphR6.reindex I A e (underlying I w A h)
    rw [map_mul,map_mul]

def signedWeight (w : I → ℤ) (b : Bool) : I → ℤ := if b then fun i=>-w i else w

def targetWeight (w : I → ℤ) (b : Bool) (e : Equiv.Perm I) : I → ℤ :=
  fun i=>signedWeight I w b (e.symm i)

theorem targetWeight_apply (w : I → ℤ) (b : Bool) (e : Equiv.Perm I) (i : I) :
    targetWeight I w b e (e i)=if b then -w i else w i := by
  cases b <;> simp [targetWeight,signedWeight]

def optionalGraph (w : I → ℤ) (b : Bool) (A : Type u) [CommRing A] :
    strictKernel I w A →* strictKernel I (signedWeight I w b) A :=
  match b with
  | false => MonoidHom.id _
  | true => graph I w A

theorem optionalGraph_val (w : I → ℤ) (b : Bool) (A : Type u) [CommRing A]
    (g : strictKernel I w A) :
    underlying I (signedWeight I w b) A (optionalGraph I w b A g)=
      if b then SpecialLinearCorrectedGraphR6.inverseTranspose I A (underlying I w A g)
      else underlying I w A g := by cases b <;> rfl

section Frobenius
variable (K : Type u) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

def word (w : I → ℤ) (r : ℕ) (b : Bool) (e : Equiv.Perm I)
    (A : Type u) [CommRing A] [Algebra K A] :
    strictKernel I w A →* strictKernel I (targetWeight I w b e) A :=
  (reindex I (signedWeight I w b) e A).comp ((optionalGraph I w b A).comp
    (kernelMap I w (SpecialLinearPolynomialActionsR8.scalarPower K p r A)))

theorem word_val (w : I → ℤ) (r : ℕ) (b : Bool) (e : Equiv.Perm I)
    (A : Type u) [CommRing A] [Algebra K A] (g : strictKernel I w A) :
    underlying I (targetWeight I w b e) A (word I K p w r b e A g)=
      SpecialLinearCorrectedGraphR6.reindex I A e
        (if b then SpecialLinearCorrectedGraphR6.inverseTranspose I A
          (SpecialLinearPolynomialActionsR8.power K I p r A (underlying I w A g))
         else SpecialLinearPolynomialActionsR8.power K I p r A (underlying I w A g)) := by
  cases b <;> rfl

theorem word_natural (w : I → ℤ) (r : ℕ) (b : Bool) (e : Equiv.Perm I)
    (A B : Type u) [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) (g : strictKernel I w A) :
    kernelMap I (targetWeight I w b e) f.toRingHom (word I K p w r b e A g)=
      word I K p w r b e B (kernelMap I w f.toRingHom g) := by
  apply underlying_injective I (targetWeight I w b e) B
  change SpecialLinearGroup.map f.toRingHom
    (underlying I (targetWeight I w b e) A (word I K p w r b e A g))=_
  rw [word_val,word_val]
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte,
    SpecialLinearPolynomialActionsR8.reindex_natural,
    SpecialLinearPolynomialActionsR8.graph_natural,
    SpecialLinearPolynomialActionsR8.power_natural]
  all_goals rfl
end Frobenius
end Feit.SpecialLinearStrictPolynomialR8
