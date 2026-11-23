import Feit.ScalarLabelAllGraphCocharacterR6

/-! An arbitrary literal dual GL conjugation-times-inverse-transpose which
fixes the original projective matrix factors through the canonical graph
permutation and an actual full-projective-centralizer matrix. Cocharacter and
positive-subgroup preservation are conclusions, not factorization premises. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.ScalarLabelProjectiveGraphFactorR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open ScalarLabelGraphPermutationR6 ScalarLabelAllGraphWeightsR6 ScalarLabelAllGraphCocharacterR6
open FullProjectiveCentralizerR6 MatrixPermutationConjugationR3 GeneralLinearCorrectedGraphR6

private theorem quotient_conjugation_factor {G Q : Type*} [Group G] [Group Q]
    (q : G →* Q) (s a g u : G)
    (hg : q (g*a*g⁻¹)=q s) (hu : q (u*a*u⁻¹)=q s) :
    q (g*u⁻¹)∈Subgroup.centralizer ({q s}:Set Q) := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  have hg' : q g*q a*(q g)⁻¹=q s := by simpa only [map_mul,map_inv] using hg
  have hu' : q u*q a*(q u)⁻¹=q s := by simpa only [map_mul,map_inv] using hu
  have hs : (q u)⁻¹*q s*q u=q a := by rw [←hu']; group
  have hh : q (g*u⁻¹)*q s*(q (g*u⁻¹))⁻¹=q s := by
    simp only [map_mul,map_inv]
    calc
      _=q g*((q u)⁻¹*q s*q u)*(q g)⁻¹ := by group
      _=q s := by rw [hs]; exact hg'
  simpa only [eq_comm] using (mul_inv_eq_iff_eq_mul.mp hh)

variable (L : Type*) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _
variable (lam : ScalarLabels L phi d n) (z : Lˣ)
  (hgraph : ∀x,weight L phi d n lam (z*x⁻¹)=weight L phi d n lam x)
include hgraph

theorem factor_mem (g : GeneralLinearGroup (Index L phi d n lam) L)
    (hfix : ProjGenLinGroup.mk (g*inverseTranspose (Index L phi d n lam) L
      (ScalarLabelProjectiveCentralizerR6.matrix L phi d n lam)*g⁻¹)=
        ProjGenLinGroup.mk (ScalarLabelProjectiveCentralizerR6.matrix L phi d n lam)) :
    g*(permutationUnit L (permutation L phi d n lam z hgraph))⁻¹∈
      fullCentralizer L (Index L phi d n lam) (ScalarLabelProjectiveCentralizerR6.matrix L phi d n lam) := by
  apply quotient_conjugation_factor ProjGenLinGroup.mk _ _ g _ hfix
  rw [←corrected_conjugation,corrected_source_matrix,map_mul,ProjGenLinGroup.mk_scalar,one_mul]

theorem factor_action (g x : GeneralLinearGroup (Index L phi d n lam) L) :
    g*inverseTranspose (Index L phi d n lam) L x*g⁻¹=
      (g*(permutationUnit L (permutation L phi d n lam z hgraph))⁻¹)*
        corrected (Index L phi d n lam) L (permutation L phi d n lam z hgraph) x*
      (g*(permutationUnit L (permutation L phi d n lam z hgraph))⁻¹)⁻¹ := by
  rw [corrected_conjugation]
  group

omit hgraph in
private theorem map_permutation (A : Type*) [CommRing A] (f : L →+* A)
    (e : Equiv.Perm (Index L phi d n lam)) :
    GeneralLinearGroup.map f (permutationUnit L e)=permutationUnit A e := by
  apply Units.ext
  ext i j
  change f ((permutationUnit L e).val i j)=(permutationUnit A e).val i j
  rw [permutationUnit_apply,permutationUnit_apply]
  split_ifs <;> simp

theorem factor_action_base (A : Type*) [CommRing A] (f : L →+* A)
    (g : GeneralLinearGroup (Index L phi d n lam) L)
    (x : GeneralLinearGroup (Index L phi d n lam) A) :
    GeneralLinearGroup.map f g*inverseTranspose (Index L phi d n lam) A x*(GeneralLinearGroup.map f g)⁻¹=
      GeneralLinearGroup.map f (g*(permutationUnit L (permutation L phi d n lam z hgraph))⁻¹)*
        corrected (Index L phi d n lam) A (permutation L phi d n lam z hgraph) x*
      (GeneralLinearGroup.map f (g*(permutationUnit L (permutation L phi d n lam z hgraph))⁻¹))⁻¹ := by
  rw [corrected_conjugation,map_mul,map_inv,map_permutation L phi d n lam A f]
  group

theorem fixes_point (g : GeneralLinearGroup (Index L phi d n lam) L)
    (hfix : ProjGenLinGroup.mk (g*inverseTranspose (Index L phi d n lam) L
      (ScalarLabelProjectiveCentralizerR6.matrix L phi d n lam)*g⁻¹)=
        ProjGenLinGroup.mk (ScalarLabelProjectiveCentralizerR6.matrix L phi d n lam))
    (A : Type*) [CommRing A] (f : L →+* A) (t : Aˣ) :
    GeneralLinearGroup.map f g*inverseTranspose (Index L phi d n lam) A
      (GeneralLinearCocharacterPointsR6.pointCocharacter _ (sourceWeights L phi d n lam z hgraph) A t)*
        (GeneralLinearGroup.map f g)⁻¹=
      GeneralLinearCocharacterPointsR6.pointCocharacter _ (sourceWeights L phi d n lam z hgraph) A t := by
  rw [factor_action_base L phi d n lam z hgraph]
  exact inner_corrected_point L phi d n lam z hgraph A f
    ⟨_,factor_mem L phi d n lam z hgraph g hfix⟩ t

theorem preserves_positive (g : GeneralLinearGroup (Index L phi d n lam) L)
    (hfix : ProjGenLinGroup.mk (g*inverseTranspose (Index L phi d n lam) L
      (ScalarLabelProjectiveCentralizerR6.matrix L phi d n lam)*g⁻¹)=
        ProjGenLinGroup.mk (ScalarLabelProjectiveCentralizerR6.matrix L phi d n lam))
    (r : ℤ) (hr : 0<r) (x : GeneralLinearGroup (Index L phi d n lam) L)
    (hx : x∈WeightedUnipotentSubgroupsR2.unitSubgroup L (sourceWeights L phi d n lam z hgraph) r hr) :
    g*inverseTranspose (Index L phi d n lam) L x*g⁻¹∈
      WeightedUnipotentSubgroupsR2.unitSubgroup L (sourceWeights L phi d n lam z hgraph) r hr := by
  rw [factor_action L phi d n lam z hgraph]
  exact inner_corrected_positive L phi d n lam z hgraph r hr
    ⟨_,factor_mem L phi d n lam z hgraph g hfix⟩ x hx

end Feit.ScalarLabelProjectiveGraphFactorR6
