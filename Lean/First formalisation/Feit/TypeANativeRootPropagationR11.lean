import Feit.TypeANativeTorusMembershipR10
import Feit.TypeAVaryingTorusTupleR10

/-! Propagation of representatives through the actual native dual local
automorphisms. The inverse exponent is used only on powers of one root.
All arrows, including the closing arrow, retain their actual signed step. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeANativeRootPropagationR11
open Matrix PairedCyclicProductToralDomainR9 ProjectiveDiagonalCentralizerR6
open TypeANativeLocalTorusChartR10 SignedPrimeTorusDenominatorR8
variable (L : Type) [Field L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  {r n : ℕ} (D : WordDatum L p r n) (lower : Bool) (T : TorusPair L p D lower)
  (xi : Lˣ) (s : dualTorusPoints L p D lower T)

theorem representative_step (j : Index r) (a : Fin n→ℤ)
    (ha : s.val.val j=ProjGenLinGroup.mk (T.dualConjugator j*
      diagonalUnit L (Fin n) (fun i=>xi^a i)*(T.dualConjugator j)⁻¹))
    (z : ℤ) (hz : ∀a : ℤ,(xi^(z*a))^(signedPrimePower p (D.step j) (D.graph j))=xi^a) :
    ∃a' : Fin n→ℤ,s.val.val (next r j)=ProjGenLinGroup.mk
      (T.dualConjugator (next r j)*diagonalUnit L (Fin n) (fun i=>xi^a' i)*
        (T.dualConjugator (next r j))⁻¹) := by
  refine ⟨fun i=>z*a ((T.permutation j).symm i),?_⟩
  apply (ProjectiveMatrixFrobeniusR7.automorphismHom (Fin n) L (dualLocal L p D j)).injective
  have he := dual_point L p D s.val.val j
  have hf : D.dual s.val.val=s.val.val := s.val.property.1
  rw [hf] at he
  rw [←he,ha,ProjectiveMatrixFrobeniusR7.automorphismHom_mk,dual_chart L p D lower T j]
  have ht : (fun i=>unitPower L p L (D.step j) (D.graph j)
      (xi^(z*a ((T.permutation j).symm (T.permutation j i)))))=(fun i=>xi^a i) := by
    funext i
    rw [Equiv.symm_apply_apply,TypeAVaryingTorusTupleR10.unitPower_eq,hz]
  rw [ht]

theorem all_representatives
    (hInv : ∀j,∃z : ℤ,∀a : ℤ,(xi^(z*a))^(signedPrimePower p (D.step j) (D.graph j))=xi^a)
    (hzero : ∃a : Fin n→ℤ,s.val.val 0=ProjGenLinGroup.mk
      (T.dualConjugator 0*diagonalUnit L (Fin n) (fun i=>xi^a i)*(T.dualConjugator 0)⁻¹)) :
    ∃a : Index r→Fin n→ℤ,∀j,s.val.val j=ProjGenLinGroup.mk
      (T.dualConjugator j*diagonalUnit L (Fin n) (fun i=>xi^a j i)*(T.dualConjugator j)⁻¹) := by
  have hex (j : Index r) : ∃a : Fin n→ℤ,s.val.val j=ProjGenLinGroup.mk
      (T.dualConjugator j*diagonalUnit L (Fin n) (fun i=>xi^a i)*(T.dualConjugator j)⁻¹) := by
    induction j using Fin.induction with
    | zero => exact hzero
    | succ j ih =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨z,hz⟩ := hInv j.castSucc
      have he := representative_step L p D lower T xi s j.castSucc a ha z hz
      have hn : next r j.castSucc=j.succ := CycleFactorReversalR9.next_castSucc r j
      simpa only [hn] using he
  choose a ha using hex
  exact ⟨a,ha⟩

theorem local_projective_equality (a : Index r→Fin n→ℤ)
    (ha : ∀j,s.val.val j=ProjGenLinGroup.mk (T.dualConjugator j*
      diagonalUnit L (Fin n) (fun i=>xi^a j i)*(T.dualConjugator j)⁻¹)) (j : Index r) :
    ProjGenLinGroup.mk (diagonalUnit L (Fin n)
      (fun i=>xi^(signedPrimePower p (D.step j) (D.graph j)*a (next r j) (T.permutation j i))))=
      ProjGenLinGroup.mk (diagonalUnit L (Fin n) (fun i=>xi^a j i)) := by
  have he := dual_point L p D s.val.val j
  have hf : D.dual s.val.val=s.val.val := s.val.property.1
  rw [hf,ha j,ha (next r j),ProjectiveMatrixFrobeniusR7.automorphismHom_mk,
    dual_chart L p D lower T j] at he
  have ht : (fun i=>unitPower L p L (D.step j) (D.graph j)
      (xi^a (next r j) (T.permutation j i)))=
      (fun i=>xi^(signedPrimePower p (D.step j) (D.graph j)*a (next r j) (T.permutation j i))) := by
    funext i
    rw [TypeAVaryingTorusTupleR10.unitPower_eq,←zpow_mul,mul_comm]
  rw [ht] at he
  simp only [map_mul,map_inv] at he
  exact (mul_left_cancel (mul_right_cancel he)).symm

end Feit.TypeANativeRootPropagationR11
