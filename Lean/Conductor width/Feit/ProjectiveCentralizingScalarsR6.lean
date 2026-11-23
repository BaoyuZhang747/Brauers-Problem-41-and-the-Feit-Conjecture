import Feit.ProjectiveDiagonalCentralizerR6

/-! Literal eigenblock scalar matrices centralize the full inverse image of
the projective centralizer exactly when their scalars are constant on the
full weighted scalar orbits. This is a matrix-point statement, not an
assertion about connected or reduced algebraic groups. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.ProjectiveCentralizingScalarsR6
open Matrix FullProjectiveCentralizerR6 ProjectiveDiagonalCentralizerR6
open WeightedScalarStabilizerR6 MatrixPermutationConjugationR3

variable (K I : Type*) [Field K] [Fintype I] [DecidableEq I]
  (lam : I→Kˣ) (b : Kˣ→Kˣ)

theorem scalar_commutes_iff_entries (g : GeneralLinearGroup I K) :
    g*diagonalUnit K I (b∘lam)=diagonalUnit K I (b∘lam)*g ↔
      ∀ i j, g.val i j≠0 → b (lam j)=b (lam i) := by
  simpa only [map_one,one_mul,Function.comp_apply] using
    twisted_commutes_iff K I (b∘lam) g 1

theorem centralizes_full_iff :
    (∀ g : fullCentralizer K I (diagonalUnit K I lam),
      g.val*diagonalUnit K I (b∘lam)=diagonalUnit K I (b∘lam)*g.val) ↔
    ∀ z∈stabilizer (multiplicity K I lam), ∀ i, b (z*lam i)=b (lam i) := by
  constructor
  · intro h z hz i
    let e := matchingPermutation K I lam z hz
    let r : fullCentralizer K I (diagonalUnit K I lam) :=
      ⟨representative K I lam z hz,representative_mem K I lam z hz⟩
    have hn : r.val.val i (e.symm i)≠0 := by
      simp [r,e,representative,permutationUnit_apply]
    have hb := (scalar_commutes_iff_entries K I lam b r.val).mp (h r) i (e.symm i) hn
    have he : lam (e.symm i)=z*lam i := by
      simpa only [e,Equiv.apply_symm_apply] using
        matchingPermutation_spec K I lam z hz (e.symm i)
    rwa [he] at hb
  · intro h g
    obtain ⟨z,hz⟩ := (mem_fullCentralizer_iff K I _ _).mp g.property
    have hH := scalar_mem_stabilizer K I lam g.val z hz
    apply (scalar_commutes_iff_entries K I lam b g.val).mpr
    intro i j hn
    rw [(twisted_commutes_iff K I lam g.val z).mp hz i j hn]
    exact h z hH i

theorem mem_centralizer_full_iff :
    diagonalUnit K I (b∘lam)∈Subgroup.centralizer
      ((fullCentralizer K I (diagonalUnit K I lam)):Set (GeneralLinearGroup I K)) ↔
    ∀ z∈stabilizer (multiplicity K I lam), ∀ i, b (z*lam i)=b (lam i) := by
  rw [← centralizes_full_iff]
  change (∀ g∈fullCentralizer K I (diagonalUnit K I lam),
    g*diagonalUnit K I (b∘lam)=diagonalUnit K I (b∘lam)*g) ↔ _
  exact ⟨fun h g => h g.val g.property,fun h g hg => h ⟨g,hg⟩⟩

theorem common_scalar (z : Kˣ) :
    diagonalUnit K I ((fun _ : Kˣ => z)∘lam)=GeneralLinearGroup.scalar I z := by
  apply Units.ext
  rfl

end Feit.ProjectiveCentralizingScalarsR6
