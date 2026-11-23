import Feit.TypeANativeLocalTorusChartR10
import Feit.CycleFactorReversalR9

/-! For an arbitrary native torus pair, actual local field automorphisms
identify torus membership across each arrow. A fixed tuple belongs to all
factors exactly when its unchanged coordinate zero belongs to that factor. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeANativeTorusMembershipR10
open Matrix PairedCyclicProductToralDomainR9
open ClassicalBlockRationalDLInterfaceR7 (torusConjugate)
open TypeANativeLocalTorusChartR10
variable (L : Type) [Field L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
variable {r n : ℕ} (D : WordDatum L p r n) (lower : Bool)
  (T : TorusPair L p D lower)

theorem primal_local_mem (i : Index r) (g : GeneralLinearGroup (Fin n) L) :
    primalLocal L p D i g∈torusConjugate L n (T.primalConjugator (next r i))↔
      g∈torusConjugate L n (T.primalConjugator i) :=
  TypeATorusChartMembershipR10.automorphism_mem L n (primalLocal L p D i)
    (T.primalConjugator i) (T.primalConjugator (next r i))
    (fun u j=>unitPower L p L (D.step i) (D.graph i) (u ((T.permutation i).symm j)))
    (tuple_surjective L p n (D.step i) (D.graph i) (T.permutation i))
    (primal_chart L p D lower T i) g

theorem dual_local_mem (i : Index r) (g : ProjGenLinGroup (Fin n) L) :
    ProjectiveMatrixFrobeniusR7.automorphismHom (Fin n) L (dualLocal L p D i) g∈
      (torusConjugate L n (T.dualConjugator i)).map ProjGenLinGroup.mk↔
    g∈(torusConjugate L n (T.dualConjugator (next r i))).map ProjGenLinGroup.mk := by
  apply TypeATorusChartMembershipR10.projective_mem L n (dualLocal L p D i)
    (T.dualConjugator (next r i)) (T.dualConjugator i)
    (fun u j=>unitPower L p L (D.step i) (D.graph i) (u (T.permutation i j)))
  · simpa only [Equiv.symm_symm] using
      tuple_surjective L p n (D.step i) (D.graph i) (T.permutation i).symm
  · exact dual_chart L p D lower T i

theorem all_iff_zero (P : Index r→Prop) (h : ∀i,P (next r i)↔P i) :
    (∀i,P i)↔P 0 := by
  constructor
  · exact fun h=>h 0
  · intro h0 i
    induction i using Fin.induction with
    | zero => exact h0
    | succ i ih =>
      have hn : next r i.castSucc=i.succ := CycleFactorReversalR9.next_castSucc r i
      simpa only [hn] using (h i.castSucc).mpr ih

theorem primal_fixed_mem (g : Index r→GeneralLinearGroup (Fin n) L)
    (hg : D.primal g=g) :
    (∀i,g i∈torusConjugate L n (T.primalConjugator i))↔
      g 0∈torusConjugate L n (T.primalConjugator 0) := by
  apply all_iff_zero
  intro i
  have hi := primal_point L p D g i
  rw [hg] at hi
  rw [hi]
  exact primal_local_mem L p D lower T i (g i)

theorem dual_fixed_mem (g : Index r→ProjGenLinGroup (Fin n) L)
    (hg : D.dual g=g) :
    (∀i,g i∈(torusConjugate L n (T.dualConjugator i)).map ProjGenLinGroup.mk)↔
      g 0∈(torusConjugate L n (T.dualConjugator 0)).map ProjGenLinGroup.mk := by
  apply all_iff_zero
  intro i
  have hi := dual_point L p D g i
  rw [hg] at hi
  rw [hi]
  exact (dual_local_mem L p D lower T i (g (next r i))).symm

theorem torus_mem (g : rationalGroup L p D lower) :
    g∈torusPoints L p D lower T↔g.val 0∈torusConjugate L n (T.primalConjugator 0) :=
  primal_fixed_mem L p D lower T g.val g.property.1

theorem dual_torus_mem (g : rationalDual L p D lower) :
    g∈dualTorusPoints L p D lower T↔
      g.val 0∈(torusConjugate L n (T.dualConjugator 0)).map ProjGenLinGroup.mk :=
  dual_fixed_mem L p D lower T g.val g.property.1

end Feit.TypeANativeTorusMembershipR10
