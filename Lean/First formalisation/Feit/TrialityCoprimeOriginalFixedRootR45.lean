import Feit.TrialityCoprimeOriginalBareRootR45
import Feit.FiniteModelFixedActionR12
import Feit.HomogeneousSkewOriginalPointCovarianceR8

/-! The original positive triality root on the SAME fixed-point group.
The pinned graph/positive Frobenius point squares derive the finite graph
relation from F-fixedness. The positive bare-root identity then supplies
the actual finite-model Domain, and the restriction is identified with the
same finite phi/gamma expression before its exact order is proved.
The actual published twisted Frobenius and order(phi)=3*f are precise
source data. No desired root, finite period, finite order or Domain for
the chosen root is an input. K is the auxiliary finite model field, not
the character-value field. The prime-to-three m=1 case is included. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityCoprimeOriginalFixedRootR45
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open FiniteModelFixedActionR12 TrialityCoprimeOriginalBareRootR45

variable (k : Type) [Field k]
  (G : Grp (Over (Spec (CommRingCat.of k))))
  (graph Fp F : End G)
  (phi gamma : MulAut (fixedPoints k F))
  (hFp : ∀ n : fixedPoints k F, n.val ≫ Fp.hom.hom=(phi n).val)
  (hgraph : ∀ n : fixedPoints k F, n.val ≫ graph.hom.hom=(gamma n).val)

include hFp hgraph in
/-- The twisted fixed-point equation derives the finite graph relation. -/
theorem finite_graph_relation (f : ℕ) (hF : F=graph*Fp^f) :
    gamma=(phi^f)⁻¹ := by
  have hp (n : fixedPoints k F) :
      n.val ≫ (Fp^f : End G).hom.hom=((phi^f) n).val :=
    HomogeneousSkewOriginalPointCovarianceR8.power_point k G Fp
      (inclusion k F) (MonoidHom.id (MulAut (fixedPoints k F))) phi hFp n f
  have he : gamma*phi^f=1 := by
    apply MulEquiv.ext
    intro n
    apply Subtype.ext
    have hn := n.property
    change n.val ≫ F.hom.hom=n.val at hn
    have hn' : n.val ≫ (graph*Fp^f : End G).hom.hom=n.val :=
      (congrArg (fun q : End G => n.val ≫ q.hom.hom) hF).symm.trans hn
    rw [End.mul_def] at hn'
    change n.val ≫ ((Fp^f : End G).hom.hom ≫ graph.hom.hom)=n.val at hn'
    rw [←Category.assoc,hp,hgraph] at hn'
    exact hn'
  calc
    gamma=(gamma*phi^f)*(phi^f)⁻¹ := by simp only [mul_assoc,mul_inv_cancel,mul_one]
    _=(phi^f)⁻¹ := by rw [he,one_mul]

variable (K : Type) [Field K] [Fintype K] [Algebra K k] [IsAlgClosed k]

include hFp hgraph in
/-- Same point restrictions identify the actual finite-model automorphism,
without substituting an isomorphic group or an arbitrary finite action. -/
theorem fixed_root_identification (b d m : ℕ)
    (hroot : (graph^b*Fp^d)^m=F)
    (hD : FiniteModelSteinbergR11.Domain K k G (graph^b*Fp^d)) :
    fixedAut k G K (graph^b*Fp^d) F
      (commute_of_power k G (graph^b*Fp^d) F m hroot) hD=gamma^b*phi^d := by
  apply MulEquiv.ext
  intro n
  apply Subtype.ext
  rw [fixedAut_val]
  change n.val ≫ (graph^b*Fp^d : End G).hom.hom=((gamma^b*phi^d) n).val
  rw [End.mul_def]
  change n.val ≫ ((Fp^d : End G).hom.hom ≫ (graph^b : End G).hom.hom)=_
  rw [←Category.assoc]
  have hp : n.val ≫ (Fp^d : End G).hom.hom=((phi^d) n).val :=
    HomogeneousSkewOriginalPointCovarianceR8.power_point k G Fp
      (inclusion k F) (MonoidHom.id (MulAut (fixedPoints k F))) phi hFp n d
  rw [hp]
  exact HomogeneousSkewOriginalPointCovarianceR8.power_point k G graph
    (inclusion k F) (MonoidHom.id (MulAut (fixedPoints k F))) gamma hgraph ((phi^d) n) b

include hFp hgraph in
/-- Original N1 supplies both exact inputs of the retained normalization:
the SAME positive scheme root and exact order of its finite restriction. -/
theorem exists_original_bare_root
    (f m : ℕ) (hf : 0<f) (hm : 0<m) (hthree : ¬3∣m) (hmf : m∣f)
    (hF : F=graph*Fp^f) (hcomm : Commute graph Fp) (hcube : graph^3=1)
    (hDomainF : FiniteModelSteinbergR11.Domain K k G F)
    (hphi : orderOf phi=3*f) :
    ∃ b c : ℕ, (b=1 ∨ b=2) ∧ b*m=3*c+1 ∧
      ∃ hroot : (graph^b*Fp^(f/m))^m=F,
      ∃ hD : FiniteModelSteinbergR11.Domain K k G (graph^b*Fp^(f/m)),
        orderOf (fixedAut k G K (graph^b*Fp^(f/m)) F
          (commute_of_power k G (graph^b*Fp^(f/m)) F m hroot) hD)=m := by
  obtain ⟨b,c,hb,hbm⟩ := positive_exponents m hm hthree
  have hd : 0<f/m := Nat.div_pos (Nat.le_of_dvd hf hmf) hm
  have hdf : (f/m)*m=f := Nat.div_mul_cancel hmf
  have hroot : (graph^b*Fp^(f/m))^m=F := by
    rw [positive_root_power graph Fp hcomm hcube b c (f/m) m f hbm hdf,←hF]
  let hD := FiniteModelSteinbergRootR12.domain_root K k G
    (graph^b*Fp^(f/m)) F m hm hroot hDomainF
  refine ⟨b,c,hb,hbm,hroot,hD,?_⟩
  rw [fixed_root_identification k G graph Fp F phi gamma hFp hgraph K b (f/m) m hroot hD]
  exact finite_root_order phi gamma b c (f/m) m f hd hbm hdf hphi
    (finite_graph_relation k G graph Fp F phi gamma hFp hgraph f hF)

end Feit.TrialityCoprimeOriginalFixedRootR45
