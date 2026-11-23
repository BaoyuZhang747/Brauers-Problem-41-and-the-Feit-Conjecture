import Feit.RegularGroupConjugationR7
import Feit.StandardLinearAbsoluteCommutantR6
import Feit.StandardUnitaryAbsoluteCommutantR6
import Feit.FullProjectiveCentralizerR6
import Feit.ScalarPrimaryIndicesR6

/-! The kernel of the literal regular GL/GU conjugation action on original
SL/SU is the entire scalar group. The SU proof uses the already proved
absolute matrix commutant in every characteristic, not an odd-field center
classification or a supplied conjugation-kernel equality. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.RegularScalarKernelR8
open Matrix

namespace Linear
variable (F : Type) [Field F] (n : ℕ)

theorem unit_scalar_of_matrix (hn : 0<n) (g : GeneralLinearGroup (Fin n) F)
    (c : F) (hc : g.val=Matrix.scalar (Fin n) c) :
    ∃ z : Fˣ,g=GeneralLinearGroup.scalar (Fin n) z := by
  have hc0 : c≠0 := by
    intro h
    have he := g.val_inv
    rw [hc,h,map_zero,zero_mul] at he
    have hh := congrArg (fun A : Matrix (Fin n) (Fin n) F => A ⟨0,hn⟩ ⟨0,hn⟩) he
    simpa using hh
  exact ⟨Units.mk0 c hc0,Units.ext hc⟩

theorem kernel_eq (hn : 0<n) : (RegularGroupConjugationR7.Linear.action F n).ker=
    (GeneralLinearGroup.scalar (Fin n) : Fˣ→*GeneralLinearGroup (Fin n) F).range := by
  ext g
  constructor
  · intro hg
    have hg' : RegularGroupConjugationR7.Linear.action F n g=1 := hg
    obtain ⟨c,hc⟩ := StandardLinearAbsoluteCommutantR6.commutant_eq_scalar
      (Fin n) F F (RingHom.id F) g.val (by
        intro x
        have he := RegularGroupConjugationR7.Linear.action_square F n g x
        rw [hg'] at he
        have hh : g*SpecialLinearGroup.toGL x=SpecialLinearGroup.toGL x*g :=
          (mul_inv_eq_iff_eq_mul).mp he.symm
        simpa using congrArg Units.val hh)
    obtain ⟨z,hz⟩ := unit_scalar_of_matrix F n hn g c hc
    exact ⟨z,hz.symm⟩
  · rintro ⟨z,rfl⟩
    change RegularGroupConjugationR7.Linear.action F n (GeneralLinearGroup.scalar (Fin n) z)=1
    apply MulEquiv.ext
    intro x
    apply RegularGroupConjugationR7.Linear.inclusion_injective F n
    rw [RegularGroupConjugationR7.Linear.action_square,GeneralLinearGroup.scalar_commute,
      mul_inv_cancel_right]
    rfl

theorem scalar_injective (hn : 0<n) : Function.Injective
    (GeneralLinearGroup.scalar (Fin n) : Fˣ→*GeneralLinearGroup (Fin n) F) := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  exact FullProjectiveCentralizerR6.scalar_injective F (Fin n)
end Linear

namespace Unitary
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open CenteredUnitaryScalarCentralizerR3 QuadraticFiniteFieldTraceOneR2
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (n : ℕ)

def scalar : normOneUnits F K hquad →* standardGU F K hquad n where
  toFun := ScalarPrimaryIndicesR6.standardScalar F K hquad n
  map_one' := Subtype.ext (map_one (GeneralLinearGroup.scalar (Fin n)))
  map_mul' x y := Subtype.ext (map_mul (GeneralLinearGroup.scalar (Fin n)) x.val y.val)

theorem scalar_val (z : normOneUnits F K hquad) :
    (scalar F K hquad n z).val=GeneralLinearGroup.scalar (Fin n) z.val := rfl

theorem scalar_injective (hn : 0<n) : Function.Injective (scalar F K hquad n) := by
  intro x y h
  apply Subtype.ext
  exact Linear.scalar_injective K n hn (congrArg Subtype.val h)

theorem scalar_range (hn : 0<n) : (scalar F K hquad n).range=
    (GeneralLinearGroup.scalar (Fin n) : Kˣ→*GeneralLinearGroup (Fin n) K).range.comap
      (standardGU F K hquad n).subtype := by
  ext g
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z.val,rfl⟩
  · rintro ⟨z,hz⟩
    change GeneralLinearGroup.scalar (Fin n) z=g.val at hz
    have hu := (mem_standardGU F K hquad n g.val).mp g.property
    rw [←congrArg Units.val hz] at hu
    change ((Matrix.diagonal (fun _ : Fin n => (z:K))).map (sigma F K hquad)).transpose *
      Matrix.diagonal (fun _ : Fin n => (z:K))=1 at hu
    rw [Matrix.diagonal_map (map_zero _),Matrix.diagonal_transpose,
      Matrix.diagonal_mul_diagonal] at hu
    have hnz : sigma F K hquad (z:K)*(z:K)=1 := by
      simpa using congrArg (fun A : Matrix (Fin n) (Fin n) K => A ⟨0,hn⟩ ⟨0,hn⟩) hu
    exact ⟨⟨z,(mem_normOneUnits F K hquad z).mpr hnz⟩,Subtype.ext hz⟩

theorem kernel_eq (hn : 3≤n) : (RegularGroupConjugationR7.Unitary.action F K hquad n).ker=
    (scalar F K hquad n).range := by
  rw [scalar_range F K hquad n (by omega)]
  ext g
  constructor
  · intro hg
    have hg' : RegularGroupConjugationR7.Unitary.action F K hquad n g=1 := hg
    obtain ⟨c,hc⟩ := StandardUnitaryAbsoluteCommutantR6.exists_scalar F K hquad n K
      (AlgHom.id F K) g.val.val (by
        intro x
        have he := RegularGroupConjugationR7.Unitary.action_square F K hquad n g x
        rw [hg'] at he
        have hh : g*toGU F K hquad n x=toGU F K hquad n x*g :=
          (mul_inv_eq_iff_eq_mul).mp he.symm
        have hv := congrArg (fun u : standardGU F K hquad n => u.val.val) hh
        change g.val.val*x.val.val=x.val.val*g.val.val at hv
        simpa using hv) hn
    obtain ⟨z,hz⟩ := Linear.unit_scalar_of_matrix K n (by omega) g.val c hc
    exact ⟨z,hz.symm⟩
  · rintro ⟨z,hz⟩
    change GeneralLinearGroup.scalar (Fin n) z=g.val at hz
    change RegularGroupConjugationR7.Unitary.action F K hquad n g=1
    apply MulEquiv.ext
    intro x
    apply RegularGroupConjugationR7.Unitary.inclusion_injective F K hquad n
    apply Subtype.ext
    change g.val*x.val*g.val⁻¹=x.val
    rw [←hz,GeneralLinearGroup.scalar_commute,mul_inv_cancel_right]
end Unitary
end Feit.RegularScalarKernelR8
