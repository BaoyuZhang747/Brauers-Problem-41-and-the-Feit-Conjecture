import Feit.FullProjectiveCentralizerR6
import Feit.GeneralLinearCocharacterPointsR6
import Feit.AlgClosedScalarLangR3
import Feit.IntegerWeightCocharacterR3
import Mathlib.Algebra.Group.Commute.Hom

/-! Centralizing the entire cocharacter over an algebraically closed field
removes every projective scalar defect, including when the characteristic
divides the matrix size. This identifies geometric-point subgroups only. -/
noncomputable section
namespace Feit.ProjectiveCocharacterCentralizerR11
open Matrix
variable (L I : Type*) [Field L] [IsAlgClosed L] [Fintype I] [DecidableEq I]

private theorem scalar_defect_power (g h : GeneralLinearGroup I L) (c : Lˣ)
    (hc : g*h=GeneralLinearGroup.scalar I c*h*g) :
    c^Fintype.card I=1 := by
  have hd := congrArg GeneralLinearGroup.det hc
  simp only [map_mul,GeneralLinearGroup.det_scalar] at hd
  have he : c^Fintype.card I*(GeneralLinearGroup.det h*GeneralLinearGroup.det g)=
      1*(GeneralLinearGroup.det h*GeneralLinearGroup.det g) := by
    calc
      _ = (c^Fintype.card I*GeneralLinearGroup.det h)*GeneralLinearGroup.det g :=
        (mul_assoc _ _ _).symm
      _ = GeneralLinearGroup.det g*GeneralLinearGroup.det h := hd.symm
      _ = _ := by rw [one_mul,mul_comm]
  exact mul_right_cancel he

/-- The whole multiplicative family, not a single projective element, is used. -/
theorem commutes_of_projective (hn : 0<Fintype.card I)
    (lam : Lˣ →* GeneralLinearGroup I L) (g : GeneralLinearGroup I L)
    (hg : ∀t : Lˣ,Commute (ProjGenLinGroup.mk g) (ProjGenLinGroup.mk (lam t))) :
    ∀t : Lˣ,Commute g (lam t) := by
  intro t
  obtain ⟨u,hu⟩ := AlgClosedScalarLangR3.units_pow_surjective L (Fintype.card I) hn t
  have hm : g∈FullProjectiveCentralizerR6.fullCentralizer L I (lam u) := by
    change ProjGenLinGroup.mk g∈Subgroup.centralizer {ProjGenLinGroup.mk (lam u)}
    exact Subgroup.mem_centralizer_singleton_iff.mpr (hg u).eq
  obtain ⟨c,hc⟩ := (FullProjectiveCentralizerR6.mem_fullCentralizer_iff L I (lam u) g).mp hm
  have hd := scalar_defect_power L I g (lam u) c hc
  have hs : SemiconjBy g (lam u) (GeneralLinearGroup.scalar I c*lam u) := hc
  have hp := hs.pow_right (Fintype.card I)
  have hsc : Commute (GeneralLinearGroup.scalar I c) (lam u) :=
    GeneralLinearGroup.scalar_commute c (lam u)
  have hcp : (GeneralLinearGroup.scalar I c)^Fintype.card I=1 := by
    rw [←map_pow,hd,map_one]
  change g*(lam u)^Fintype.card I=
    (GeneralLinearGroup.scalar I c*lam u)^Fintype.card I*g at hp
  rw [hsc.mul_pow,hcp,one_mul] at hp
  have hl : (lam u)^Fintype.card I=lam t := (map_pow lam u _).symm.trans (congrArg lam hu)
  rw [hl] at hp
  exact hp

/-- Literal integer weights are separated by all geometric field units. -/
theorem mem_weightCentralizer_iff (w : I → ℤ) (g : GeneralLinearGroup I L) :
    g∈GeneralLinearWeightCentralizerR6.centralizer I w L ↔
      ∀t : Lˣ,Commute g (GeneralLinearCocharacterPointsR6.pointCocharacter I w L t) := by
  constructor
  · intro hg t
    exact GeneralLinearCocharacterPointsR6.commutes_of_mem I w L ⟨g,hg⟩ t
  · intro hg
    apply (GeneralLinearWeightCentralizerR6.mem_centralizer I w L g).mpr
    intro i j hij
    obtain ⟨t,ht⟩ := IntegerWeightCocharacterR3.exists_unit_zpow_ne L (w i) (w j) hij
    by_contra hx
    have he := congrArg (fun a : GeneralLinearGroup I L=>a.val i j) (hg t).eq
    simp only [Units.val_mul,GeneralLinearCocharacterPointsR6.point_matrix,
      Matrix.mul_diagonal,Matrix.diagonal_mul] at he
    have ht' : ((t^w i : Lˣ) : L)=((t^w j : Lˣ) : L) :=
      mul_right_cancel₀ hx (he.symm.trans (mul_comm _ _))
    exact ht (Units.ext ht')

/-- The actual projective image is the full geometric-point centralizer of
the whole cocharacter. No assertion about reduced group schemes is made. -/
theorem mem_projective_weightCentralizer_iff (hn : 0<Fintype.card I)
    (w : I → ℤ) (x : ProjGenLinGroup I L) :
    x∈(GeneralLinearWeightCentralizerR6.centralizer I w L).map ProjGenLinGroup.mk ↔
      ∀t : Lˣ,Commute x
        (ProjGenLinGroup.mk (GeneralLinearCocharacterPointsR6.pointCocharacter I w L t)) := by
  constructor
  · rintro ⟨g,hg,rfl⟩ t
    exact ((mem_weightCentralizer_iff L I w g).mp hg t).map ProjGenLinGroup.mk
  · intro hx
    obtain ⟨g,rfl⟩ := ProjGenLinGroup.mk_surjective x
    refine ⟨g,?_,rfl⟩
    exact (mem_weightCentralizer_iff L I w g).mpr
      (commutes_of_projective L I hn
        (GeneralLinearCocharacterPointsR6.pointCocharacter I w L) g hx)

end Feit.ProjectiveCocharacterCentralizerR11
