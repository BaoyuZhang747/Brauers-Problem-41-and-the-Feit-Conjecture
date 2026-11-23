import Feit.TrialityCoprimeOriginalFixedRootR45
import Feit.TrialityOriginalFullRealizationR48

/-! The original positive Steinberg root generates the SAME selected
cyclic subgroup, although it need not equal its canonical positive
generator. Reuse the retained bare-root existence/Domain/order theorem;
only the missing coprime-generator subgroup comparison is added here.
The source cardinality m is the actual no-primary stabilizer order. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityOriginalRootActorSubgroupR49
open TrialityCoprimeOriginalBareRootR45

theorem finite_root_subgroup {G : Type*} [Group G]
    (phi gamma : G) (b c d m f : ℕ) (hd : 0<d)
    (hbm : b*m=3*c+1) (hf : d*m=f)
    (hphi : orderOf phi=3*f) (hgamma : gamma=(phi^f)⁻¹) :
    Subgroup.zpowers (gamma^b*phi^d)=Subgroup.zpowers (phi^(3*d)) := by
  have he : f*b=d+3*d*c := by
    calc
      f*b=(d*m)*b := by rw [hf]
      _=d*(b*m) := by ring
      _=d*(3*c+1) := by rw [hbm]
      _=d+3*d*c := by ring
  have hword : gamma^b*phi^d=((phi^(3*d))^c)⁻¹ := by
    rw [hgamma,inv_pow,←pow_mul,he,pow_add,mul_inv_rev,mul_assoc,
      inv_mul_cancel,mul_one,pow_mul]
  have hd0 : 3*d≠0 := by omega
  have hdiv : 3*d∣orderOf phi := by
    rw [hphi,←hf]
    exact ⟨m,by ring⟩
  have hbase : orderOf (phi^(3*d))=m := by
    rw [orderOf_pow_of_dvd hd0 hdiv,hphi,←hf,←Nat.mul_assoc]
    simp [hd.ne']
  have hc : c.Coprime (orderOf (phi^(3*d))) := by
    rw [hbase]
    exact correction_coprime b c m hbm
  rw [hword,Subgroup.zpowers_inv]
  apply le_antisymm (Subgroup.zpowers_le_of_mem (Subgroup.npow_mem_zpowers _ c))
  exact Subgroup.zpowers_le.mpr (mem_zpowers_pow_iff.mpr hc)

theorem finite_root_selected_subgroup {S : Type} [Group S] [Fintype S]
    (phi gamma : MulAut S) (chi : Irr S)
    (b c d m f : ℕ) (hd : 0<d) (hm : 0<m)
    (hbm : b*m=3*c+1) (hf : d*m=f)
    (hphi : orderOf phi=3*f) (hgamma : gamma=(phi^f)⁻¹)
    (hcard : Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)=m) :
    Subgroup.zpowers (gamma^b*phi^d)=
      Subgroup.zpowers (phi^TrialityOriginalFullRealizationR48.selectedPower phi chi) := by
  have hselected : TrialityOriginalFullRealizationR48.selectedPower phi chi=3*d := by
    unfold TrialityOriginalFullRealizationR48.selectedPower
    rw [hphi,hcard,←hf,←Nat.mul_assoc]
    exact Nat.mul_div_cancel _ hm
  rw [hselected]
  exact finite_root_subgroup phi gamma b c d m f hd hbm hf hphi hgamma

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8 FiniteModelFixedActionR12

/-- Retained original root existence supplies the same root/domain/order;
its cyclic actor is now identified correctly by subgroup equality. -/
theorem exists_original_selected_root
    (k : Type) [Field k] (G : Grp (Over (Spec (CommRingCat.of k))))
    (graph Fp F : End G) [Fintype (fixedPoints k F)]
    (phi gamma : MulAut (fixedPoints k F))
    (hFp : ∀ n : fixedPoints k F, n.val ≫ Fp.hom.hom=(phi n).val)
    (hgraph : ∀ n : fixedPoints k F, n.val ≫ graph.hom.hom=(gamma n).val)
    (K : Type) [Field K] [Fintype K] [Algebra K k] [IsAlgClosed k]
    (chi : Irr (fixedPoints k F))
    (f m : ℕ) (hf : 0<f) (hm : 0<m) (hthree : ¬3∣m) (hmf : m∣f)
    (hF : F=graph*Fp^f) (hcomm : Commute graph Fp) (hcube : graph^3=1)
    (hDomainF : FiniteModelSteinbergR11.Domain K k G F)
    (hphi : orderOf phi=3*f)
    (hcard : Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)=m) :
    ∃ b c : ℕ, (b=1 ∨ b=2) ∧ b*m=3*c+1 ∧
      ∃ hroot : (graph^b*Fp^(f/m))^m=F,
      ∃ hD : FiniteModelSteinbergR11.Domain K k G (graph^b*Fp^(f/m)),
        orderOf (fixedAut k G K (graph^b*Fp^(f/m)) F
          (commute_of_power k G (graph^b*Fp^(f/m)) F m hroot) hD)=m ∧
        Subgroup.zpowers (fixedAut k G K (graph^b*Fp^(f/m)) F
          (commute_of_power k G (graph^b*Fp^(f/m)) F m hroot) hD)=
          Subgroup.zpowers (phi^TrialityOriginalFullRealizationR48.selectedPower phi chi) := by
  have hbare := TrialityCoprimeOriginalFixedRootR45.exists_original_bare_root
    k G graph Fp F phi gamma hFp hgraph K f m hf hm hthree hmf hF hcomm hcube hDomainF hphi
  rcases hbare with ⟨b,c,hb,hbm,hroot,hD,horder⟩
  refine ⟨b,c,hb,hbm,hroot,hD,horder,?_⟩
  rw [TrialityCoprimeOriginalFixedRootR45.fixed_root_identification
    k G graph Fp F phi gamma hFp hgraph K b (f/m) m hroot hD]
  exact finite_root_selected_subgroup phi gamma chi b c (f/m) m f
    (Nat.div_pos (Nat.le_of_dvd hf hmf) hm) hm hbm (Nat.div_mul_cancel hmf)
    hphi (TrialityCoprimeOriginalFixedRootR45.finite_graph_relation
      k G graph Fp F phi gamma hFp hgraph f hF) hcard

#check finite_root_subgroup
#check finite_root_selected_subgroup
set_option pp.maxSteps 20000 in
#check exists_original_selected_root
end Feit.TrialityOriginalRootActorSubgroupR49
