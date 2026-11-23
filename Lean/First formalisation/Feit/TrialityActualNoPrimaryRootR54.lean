import Feit.TrialityOriginalRootActorSubgroupR49
import Mathlib.GroupTheory.Coset.Card

/-! Original T2 no-three-part branch: the stabilizer order is taken from
the prescribed character itself. Lagrange and the branch's coprimality remove
the free m, cardinality equality and m-divides-f hypotheses from the retained
root constructor. Its Steinberg root, domain, order and selected subgroup are
the same retained ones. No root arithmetic or finite-Levi theory is rebuilt.
-/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityActualNoPrimaryRootR54
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8 FiniteModelFixedActionR12

theorem exists_root_for_original_character
    (k : Type) [Field k] (G : Grp (Over (Spec (CommRingCat.of k))))
    (graph Fp F : End G) [Fintype (fixedPoints k F)]
    (phi gamma : MulAut (fixedPoints k F))
    (hFp : ∀ n : fixedPoints k F, n.val ≫ Fp.hom.hom=(phi n).val)
    (hgraph : ∀ n : fixedPoints k F, n.val ≫ graph.hom.hom=(gamma n).val)
    (K : Type) [Field K] [Fintype K] [Algebra K k] [IsAlgClosed k]
    (chi : Irr (fixedPoints k F))
    (f : ℕ) (hf : 0<f)
    (hthree : ¬3 ∣ Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))
    (hF : F=graph*Fp^f) (hcomm : Commute graph Fp) (hcube : graph^3=1)
    (hDomainF : FiniteModelSteinbergR11.Domain K k G F)
    (hphi : orderOf phi=3*f) :
    let m := Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)
    ∃ b c : ℕ, (b=1 ∨ b=2) ∧ b*m=3*c+1 ∧
      ∃ hroot : (graph^b*Fp^(f/m))^m=F,
      ∃ hD : FiniteModelSteinbergR11.Domain K k G (graph^b*Fp^(f/m)),
        orderOf (fixedAut k G K (graph^b*Fp^(f/m)) F
          (commute_of_power k G (graph^b*Fp^(f/m)) F m hroot) hD)=m ∧
        Subgroup.zpowers (fixedAut k G K (graph^b*Fp^(f/m)) F
          (commute_of_power k G (graph^b*Fp^(f/m)) F m hroot) hD)=
          Subgroup.zpowers (phi^TrialityOriginalFullRealizationR48.selectedPower phi chi) := by
  letI : Finite (MulAut (fixedPoints k F)) :=
    Finite.of_injective
      (fun a : MulAut (fixedPoints k F) => (a : fixedPoints k F → fixedPoints k F))
      DFunLike.coe_injective
  have hm : 0 < Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi) := Nat.card_pos
  have hdiv : Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi) ∣ 3*f := by
    rw [← hphi]
    simpa only [Nat.card_zpowers] using
      Subgroup.card_subgroup_dvd_card (CyclicCharacterStabilizerR12.stabilizer phi chi)
  have hcop : (Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)).Coprime 3 :=
    ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hthree).symm
  have hmf := hcop.dvd_of_dvd_mul_left hdiv
  exact TrialityOriginalRootActorSubgroupR49.exists_original_selected_root
    k G graph Fp F phi gamma hFp hgraph K chi f
    (Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)) hf hm hthree hmf
    hF hcomm hcube hDomainF hphi rfl

end Feit.TrialityActualNoPrimaryRootR54
