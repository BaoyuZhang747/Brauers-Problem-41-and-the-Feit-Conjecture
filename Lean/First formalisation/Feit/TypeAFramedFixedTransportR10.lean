import Feit.TypeACyclicMatrixRestrictionsR10
import Feit.TypeACorrectedWordPointsR9
import Feit.TypeAFramePolynomialConjugationR9

/-! Fixed groups of the actual framed point word are transported through
its constructed coordinate conjugation. No conjugation-square or subgroup
preservation premise is supplied in the matrix specialization. -/
noncomputable section
namespace Feit.TypeAFramedFixedTransportR10
open LangFixedTransporterR3

variable (G : Type) [Group G]

def conjugatedRestrictedEquiv (K : Subgroup G) (e a : MulAut G)
    (hK : ∀x,e x∈K↔x∈K) :
    (fixedSubgroup (e*a*e⁻¹) ⊓ K : Subgroup G)≃*(fixedSubgroup a ⊓ K : Subgroup G) where
  toFun x := ⟨e.symm x.val,by
    apply e.injective
    exact x.property.1.trans (e.apply_symm_apply x.val).symm,
    (hK (e.symm x.val)).mp (by rw [MulEquiv.apply_symm_apply]; exact x.property.2)⟩
  invFun x := ⟨e x.val,by
    change e (a (e.symm (e x.val)))=e x.val
    rw [MulEquiv.symm_apply_apply]
    exact congrArg e (show a x.val=x.val from x.property.1),
    (hK x.val).mpr x.property.2⟩
  left_inv x := Subtype.ext (e.apply_symm_apply x.val)
  right_inv x := Subtype.ext (e.symm_apply_apply x.val)
  map_mul' x y := Subtype.ext (e.symm.map_mul x.val y.val)

open Matrix TypeATorusForwardConjugationR8 TypeACorrectedWordPointsR9
open TypeACyclicMatrixRestrictionsR10
variable (J I L : Type) [Fintype I] [DecidableEq I] [Field L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (s : Equiv.Perm J) (step : J→ℕ) (graph : J→Bool) (perm : J→Equiv.Perm I)
  (H : J→GeneralLinearGroup I L)

def frameAut : MulAut (J→GeneralLinearGroup I L) :=
  MulEquiv.piCongrRight (fun j=>MulAut.conj (H j))

def bareAut : MulAut (J→GeneralLinearGroup I L) :=
  productAut J (GeneralLinearGroup I L) s
    (fun j=>WeightCentralizerFrobeniusPowerR6.ambient I L (perm j) (graph j)
      (iterateFrobeniusEquiv L p (step j)))

def framedAut : MulAut (J→GeneralLinearGroup I L) :=
  primalAut J I L p s step graph perm
    (TypeAFramePolynomialConjugationR9.inner J I L p step graph perm s H)

theorem self_base (g : GeneralLinearGroup I L) :
    GeneralLinearGroup.map (algebraMap L L) g=g := Units.ext rfl

theorem framed_square (g : J→GeneralLinearGroup I L) :
    framedAut J I L p s step graph perm H (frameAut J I L H g)=
      frameAut J I L H (bareAut J I L p s step graph perm g) := by
  funext j
  change TypeAFramePolynomialConjugationR9.inner J I L p step graph perm s H j *
    WeightCentralizerFrobeniusPowerR6.ambient I L (perm j) (graph j)
      (iterateFrobeniusEquiv L p (step j)) (H (s j)*g (s j)*(H (s j))⁻¹) *
    (TypeAFramePolynomialConjugationR9.inner J I L p step graph perm s H j)⁻¹ =
      H j * WeightCentralizerFrobeniusPowerR6.ambient I L (perm j) (graph j)
        (iterateFrobeniusEquiv L p (step j)) (g (s j)) * (H j)⁻¹
  simp only [ambient_polynomial,TypeAFramePolynomialConjugationR9.inner,map_mul,map_inv]
  group

theorem framed_eq : framedAut J I L p s step graph perm H=
    frameAut J I L H*bareAut J I L p s step graph perm*(frameAut J I L H)⁻¹ := by
  apply MulEquiv.ext
  intro g
  obtain ⟨x,rfl⟩ := (frameAut J I L H).surjective g
  change framedAut J I L p s step graph perm H (frameAut J I L H x)=
    frameAut J I L H (bareAut J I L p s step graph perm
      ((frameAut J I L H).symm (frameAut J I L H x)))
  rw [MulEquiv.symm_apply_apply]
  exact framed_square J I L p s step graph perm H x

/-- Every coordinate is restricted by its actual determinant/weight subgroup. -/
def restrictedEquiv (weight : I→ℤ) (hH : ∀j,H j∈GeneralLinearWeightCentralizerR6.centralizer I weight L)
    (lower : Bool) :
    (fixedSubgroup (framedAut J I L p s step graph perm H) ⊓
      Subgroup.pi Set.univ (fun _=>primalCarrier I L weight lower) : Subgroup (J→GeneralLinearGroup I L))≃*
    (fixedSubgroup (bareAut J I L p s step graph perm) ⊓
      Subgroup.pi Set.univ (fun _=>primalCarrier I L weight lower) : Subgroup (J→GeneralLinearGroup I L)) :=
  (MulEquiv.subgroupCongr (show
    (fixedSubgroup (framedAut J I L p s step graph perm H) ⊓
      Subgroup.pi Set.univ (fun _=>primalCarrier I L weight lower) : Subgroup (J→GeneralLinearGroup I L)) =
    (fixedSubgroup (frameAut J I L H*bareAut J I L p s step graph perm*(frameAut J I L H)⁻¹) ⊓
      Subgroup.pi Set.univ (fun _=>primalCarrier I L weight lower) : Subgroup (J→GeneralLinearGroup I L)) from by rw [framed_eq])).trans
    (conjugatedRestrictedEquiv (J→GeneralLinearGroup I L)
      (Subgroup.pi Set.univ (fun _=>primalCarrier I L weight lower) : Subgroup (J→GeneralLinearGroup I L))
      (frameAut J I L H) (bareAut J I L p s step graph perm) (by
        intro g
        constructor <;> intro hg j hj
        · exact (frame_primal_mem_iff I L weight lower (H j) (g j) (hH j)).mp (hg j hj)
        · exact (frame_primal_mem_iff I L weight lower (H j) (g j) (hH j)).mpr (hg j hj)))

@[simp] theorem restrictedEquiv_value (weight : I→ℤ)
    (hH : ∀j,H j∈GeneralLinearWeightCentralizerR6.centralizer I weight L) (lower : Bool)
    (x : (fixedSubgroup (framedAut J I L p s step graph perm H) ⊓
      Subgroup.pi Set.univ (fun _=>primalCarrier I L weight lower) : Subgroup (J→GeneralLinearGroup I L))) :
    (restrictedEquiv J I L p s step graph perm H weight hH lower x).val=
      (frameAut J I L H).symm x.val := rfl

end Feit.TypeAFramedFixedTransportR10
