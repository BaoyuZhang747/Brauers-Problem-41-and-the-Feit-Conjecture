import Feit.StandardUnitaryCenterScalarR6
import Feit.FiniteCyclicPowerKernelR6
import Feit.ScalarPrimaryIndicesR6

/-! The actual whole SU center is identified, with its scalar unchanged,
with n-torsion in the quadratic norm-one group. Its cardinal and integer
power kernels follow from actual finite cyclic group counts. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.StandardUnitaryCenterEquivalenceR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open CenteredUnitaryScalarCentralizerR3 QuadraticFiniteFieldTraceOneR2
open StandardUnitaryCenterScalarR6 FiniteCyclicPowerKernelR6

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (n : ℕ)

abbrev ScalarTorsion := (powMonoidHom n : normOneUnits F K hquad →* normOneUnits F K hquad).ker

def torsionScalar (x : ScalarTorsion F K hquad n) : standardSU F K hquad n :=
  ⟨(ScalarPrimaryIndicesR6.standardScalar F K hquad n x.val).val,by
    rw [mem_standardSU]
    refine ⟨(ScalarPrimaryIndicesR6.standardScalar F K hquad n x.val).property,?_⟩
    change Matrix.det (Matrix.scalar (Fin n) (x.val.val:K))=1
    simp only [Matrix.scalar_apply,Matrix.det_diagonal,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact congrArg (fun z : normOneUnits F K hquad => (z.val:K)) x.property⟩

theorem torsionScalar_central (x : ScalarTorsion F K hquad n) :
    torsionScalar F K hquad n x ∈ Subgroup.center (standardSU F K hquad n) := by
  apply Subgroup.mem_center_iff.mpr
  intro B
  apply Subtype.ext
  apply Units.ext
  change B.val.val * Matrix.scalar (Fin n) (x.val.val:K)=
    Matrix.scalar (Fin n) (x.val.val:K)*B.val.val
  exact (Matrix.scalar_commute (n:=Fin n) (x.val.val:K) (Commute.all _) B.val.val).symm

def scalarCenterHom : ScalarTorsion F K hquad n →*
    Subgroup.center (standardSU F K hquad n) where
  toFun x := ⟨torsionScalar F K hquad n x,torsionScalar_central F K hquad n x⟩
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_one (Matrix.GeneralLinearGroup.scalar (Fin n))
  map_mul' x y := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_mul (Matrix.GeneralLinearGroup.scalar (Fin n)) x.val.val y.val.val

theorem scalarCenterHom_injective (hn : 0<n) :
    Function.Injective (scalarCenterHom F K hquad n) := by
  intro x y he
  have he' := congrArg (fun z : Subgroup.center (standardSU F K hquad n) =>
    z.val.val.val ⟨0,hn⟩ ⟨0,hn⟩) he
  apply Subtype.ext
  apply Subtype.ext
  apply Units.ext
  change Matrix.diagonal (fun _ : Fin n => (x.val.val:K)) ⟨0,hn⟩ ⟨0,hn⟩=
    Matrix.diagonal (fun _ : Fin n => (y.val.val:K)) ⟨0,hn⟩ ⟨0,hn⟩ at he'
  simpa only [Matrix.diagonal_apply_eq] using he'

theorem scalarCenterHom_surjective (hn : 3≤n) (h2 : (2:K)≠0) :
    Function.Surjective (scalarCenterHom F K hquad n) := by
  intro A
  let i : Fin n := ⟨0,by omega⟩
  let r : K := A.val.val.val i i
  have hs : A.val.val.val=Matrix.scalar (Fin n) r := central_eq_scalar F K hquad n hn h2 A i
  have hp : r^n=1 := by
    have hd := ((mem_standardSU F K hquad n A.val.val).mp A.val.property).2
    rw [hs] at hd
    simp only [Matrix.scalar_apply,Matrix.det_diagonal,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hd
    exact hd
  have hr : sigma F K hquad r*r=1 := by
    have hg := (mem_standardGU F K hquad n A.val.val).mp A.val.property.1
    rw [hs] at hg
    have hgi := congrArg (fun M : Matrix (Fin n) (Fin n) K => M i i) hg
    simpa only [Matrix.scalar_apply,Matrix.diagonal_map (map_zero _),
      Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal,Matrix.diagonal_apply_eq,
      Matrix.one_apply_eq] using hgi
  let : NeZero n := ⟨by omega⟩
  let ru : rootsOfUnity n K := rootsOfUnity.mkOfPowEq r hp
  have hru : (ru.val:K)=r := rootsOfUnity.val_mkOfPowEq_coe _ _
  let x : normOneUnits F K hquad := ⟨ru.val,by
    rw [mem_normOneUnits]
    simpa only [hru] using hr⟩
  have hx : x^n=1 := Subtype.ext ru.property
  let y : ScalarTorsion F K hquad n := ⟨x,hx⟩
  refine ⟨y,?_⟩
  apply Subtype.ext
  apply Subtype.ext
  apply Units.ext
  change Matrix.scalar (Fin n) (ru.val:K)=A.val.val.val
  rw [hru]
  exact hs.symm

def centerEquiv (hn : 3≤n) (h2 : (2:K)≠0) :
    Subgroup.center (standardSU F K hquad n) ≃* ScalarTorsion F K hquad n :=
  (MulEquiv.ofBijective (scalarCenterHom F K hquad n)
    ⟨scalarCenterHom_injective F K hquad n (by omega),
      scalarCenterHom_surjective F K hquad n hn h2⟩).symm

theorem centerEquiv_scalar (hn : 3≤n) (h2 : (2:K)≠0)
    (A : Subgroup.center (standardSU F K hquad n)) :
    A.val=torsionScalar F K hquad n (centerEquiv F K hquad n hn h2 A) := by
  exact (congrArg Subtype.val ((centerEquiv F K hquad n hn h2).symm_apply_apply A)).symm

theorem center_card (hn : 3≤n) (h2 : (2:K)≠0) :
    Nat.card (Subgroup.center (standardSU F K hquad n))=Nat.gcd n (Nat.card F+1) := by
  let : Finite K := finite_extension F K hquad
  rw [Nat.card_congr (centerEquiv F K hquad n hn h2).toEquiv]
  change Nat.card (powMonoidHom n : normOneUnits F K hquad →* normOneUnits F K hquad).ker=_
  rw [IsCyclic.card_powMonoidHom_ker,FiniteFieldPowerIndexR3.normOneUnits_card,Nat.gcd_comm]

theorem center_isCyclic (hn : 3≤n) (h2 : (2:K)≠0) :
    IsCyclic (Subgroup.center (standardSU F K hquad n)) := by
  let : Finite K := finite_extension F K hquad
  exact isCyclic_of_injective (centerEquiv F K hquad n hn h2).toMonoidHom
    (centerEquiv F K hquad n hn h2).injective

theorem center_power_kernel_card (hn : 3≤n) (h2 : (2:K)≠0) (E : ℤ) :
    Nat.card {z : Subgroup.center (standardSU F K hquad n) // z^E=1}=
      Nat.gcd (Nat.gcd n (Nat.card F+1)) E.natAbs := by
  let : Finite K := finite_extension F K hquad
  let e := centerEquiv F K hquad n hn h2
  let ek : {z : Subgroup.center (standardSU F K hquad n) // z^E=1} ≃
      (zpowGroupHom E : ScalarTorsion F K hquad n →* ScalarTorsion F K hquad n).ker :=
    { toFun := fun z => ⟨e z.val,by change e z.val ^ E=1; rw [← map_zpow,z.property,map_one]⟩
      invFun := fun z => ⟨e.symm z.val,by
        rw [← map_zpow]
        have hz : z.val^E=1 := z.property
        rw [hz,map_one]⟩
      left_inv := fun z => Subtype.ext (e.symm_apply_apply z.val)
      right_inv := fun z => Subtype.ext (e.apply_symm_apply z.val) }
  rw [Nat.card_congr ek,zpow_kernel_card]
  rw [← Nat.card_congr e.toEquiv,center_card F K hquad n hn h2]

end Feit.StandardUnitaryCenterEquivalenceR6
