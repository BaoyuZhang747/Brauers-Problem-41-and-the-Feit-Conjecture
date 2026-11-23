import Feit.TwoStepWordExtensionR7
import Feit.SemidirectWordComparisonR7

/-! The two-step carrier in the FULL algebraic semidirect product. All matrix
and Frobenius coordinates are retained. Conjugation and commutator membership
are reduced to the literal correcting elements, not equalities modulo center. -/
noncomputable section
namespace Feit.SemidirectSourceExtensionR7
open SemidirectFrobeniusRootR7 CorrectedAutomorphismNormR6
variable {G : Type*} [Group G]

def embedded (M : Subgroup G) : Subgroup (Envelope G) :=
  M.map SemidirectProduct.inl

theorem element_mem (M : Subgroup G) (x : G) : element G x 1∈embedded M ↔ x∈M := by
  constructor
  · rintro ⟨y,hy,he⟩
    have hxy : y=x := congrArg (fun z : Envelope G => z.left) he
    exact hxy ▸ hy
  · intro hx
    exact ⟨x,hx,rfl⟩

theorem conjugate_inl (y x : G) (f : MulAut G) :
    element G y f*element G x 1*(element G y f)⁻¹=
      element G ((MulAut.conj y*f) x) 1 := by
  apply mul_inv_eq_iff_eq_mul.mpr
  apply SemidirectProduct.ext
  · change y*f x=(y*f x*y⁻¹)*(1:MulAut G) y
    change y*f x=(y*f x*y⁻¹)*y
    group
  · change f*1=1*f
    simp

theorem element_normalizes (M : Subgroup G) (y : G) (f : MulAut G)
    (hpres : ∀x,(MulAut.conj y*f) x∈M ↔ x∈M) :
    element G y f∈Subgroup.normalizer ((embedded M : Subgroup (Envelope G)) : Set (Envelope G)) := by
  have hsquare : (MulAut.conj (element G y f)).toMonoidHom.comp
      (SemidirectProduct.inl : G→*Envelope G)=
      (SemidirectProduct.inl : G→*Envelope G).comp (MulAut.conj y*f).toMonoidHom := by
    apply MonoidHom.ext
    intro x
    exact conjugate_inl y x f
  have hM : M.map (MulAut.conj y*f).toMonoidHom=M := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (hpres z).mpr hz
    · intro hx
      refine ⟨(MulAut.conj y*f).symm x,?_,MulEquiv.apply_symm_apply _ _⟩
      exact (hpres _).mp (by simpa only [MulEquiv.apply_symm_apply] using hx)
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  change (M.map SemidirectProduct.inl).map _=M.map SemidirectProduct.inl
  rw [Subgroup.map_map]
  change M.map ((MulAut.conj (element G y f)).toMonoidHom.comp (SemidirectProduct.inl : G→*Envelope G))=M.map SemidirectProduct.inl
  rw [hsquare,←Subgroup.map_map,hM]

theorem commutator (f g : MulAut G) (hc : Commute f g) (y z : G) :
    element G y f*element G z g*(element G z g*element G y f)⁻¹=
      element G (y*f z*(z*g y)⁻¹) 1 := by
  apply mul_inv_eq_iff_eq_mul.mpr
  apply SemidirectProduct.ext
  · change y*f z=(y*f z*(z*g y)⁻¹)*(1:MulAut G) (z*g y)
    change y*f z=(y*f z*(z*g y)⁻¹)*(z*g y)
    group
  · change f*g=1*(g*f)
    simpa only [one_mul] using hc.eq

variable (M : Subgroup G) (f g F : MulAut G) (y z : G)
def B00 : Subgroup (Envelope G) :=
  TwoStepWordExtensionR7.middle (embedded M) (element G z g) (element G 1 F)
def B0 : Subgroup (Envelope G) :=
  TwoStepWordExtensionR7.upper (embedded M) (element G z g) (element G 1 F) (element G y f)

theorem field_normalizes_B00
    (hpres : ∀x,(MulAut.conj y*f) x∈M ↔ x∈M)
    (hfg : Commute f g) (hfF : Commute f F)
    (hcomm : y*f z*(z*g y)⁻¹∈M) (hF : y*(F y)⁻¹∈M) :
    element G y f∈Subgroup.normalizer ((B00 M g F z : Subgroup (Envelope G)) : Set (Envelope G)) := by
  apply TwoStepWordExtensionR7.field_normalizes_middle
    (embedded M) (element G z g) (element G 1 F) (element G y f)
    (element_normalizes M y f hpres)
  · rw [commutator f g hfg,element_mem]
    exact hcomm
  · rw [commutator f F hfF,element_mem]
    simpa only [map_one,mul_one,one_mul] using hF

theorem B00_normal
    (hpres : ∀x,(MulAut.conj y*f) x∈M ↔ x∈M)
    (hfg : Commute f g) (hfF : Commute f F)
    (hcomm : y*f z*(z*g y)⁻¹∈M) (hF : y*(F y)⁻¹∈M) :
    ((B00 M g F z).subgroupOf (B0 M f g F y z)).Normal :=
  TwoStepWordExtensionR7.middle_normal _ _ _ _
    (field_normalizes_B00 M f g F y z hpres hfg hfF hcomm hF)

theorem linear_power_mem (r : ℕ) (hroot : f^r=F)
    (hnorm : orderedNorm f y r∈M) :
    (element G y f)^r∈B00 M g F z := by
  rw [element_power,hroot]
  have he : element G (orderedNorm f y r) F=
      element G (orderedNorm f y r) 1*element G 1 F := by
    apply SemidirectProduct.ext <;> simp [element,SemidirectProduct.mul_left,SemidirectProduct.mul_right]
  rw [he]
  exact (B00 M g F z).mul_mem
    (TwoStepWordExtensionR7.le_middle _ _ _ ((element_mem M _).mpr hnorm))
    (TwoStepWordExtensionR7.frobenius_mem _ _ _)

theorem unitary_power_mem (r : ℕ) (hroot : f^r=g*F)
    (hnorm : orderedNorm f y r*z⁻¹∈M) :
    (element G y f)^r∈B00 M g F z := by
  have hd : (element G y f)^r*(element G z g*element G 1 F)⁻¹∈B00 M g F z := by
    rw [SemidirectWordComparisonR7.power_compare G f g F r hroot]
    exact TwoStepWordExtensionR7.le_middle _ _ _ ((element_mem M _).mpr hnorm)
  have ht : element G z g*element G 1 F∈B00 M g F z :=
    (B00 M g F z).mul_mem (TwoStepWordExtensionR7.graph_mem _ _ _)
      (TwoStepWordExtensionR7.frobenius_mem _ _ _)
  simpa only [mul_assoc,inv_mul_cancel,mul_one] using (B00 M g F z).mul_mem hd ht
end Feit.SemidirectSourceExtensionR7
