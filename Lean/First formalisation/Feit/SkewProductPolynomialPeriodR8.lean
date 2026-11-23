import Feit.SkewEndomorphismNaturalityR8
import Feit.SpecialLinearPolynomialPeriodR8

/-! Genuine positive product Frobenius for the skew scheme word. The
product power is derived from actual commuting scheme maps and the literal
full-field word period, including the graph and permutation factors. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.SkewProductPolynomialPeriodR8
open CyclicEndomorphismFixedR8 SkewGroupSchemeFixedR8 SkewEndomorphismNaturalityR8
universe v u
section Categorical
variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]

theorem productMap_comp {G H J : C} (a : G ⟶ H) (b : H ⟶ J) (r : ℕ) :
    productMap a r ≫ productMap b r=productMap (a ≫ b) r := by
  apply Pi.hom_ext
  intro d
  simp only [Category.assoc,productMap_projection,productMap_projection_assoc]

theorem productMap_pow (G : C) (F : End G) (r m : ℕ) :
    (End.of (productMap F r))^m=productMap (F^m : End G) r := by
  induction m with
  | zero =>
    apply Pi.hom_ext
    intro d
    simp only [pow_zero,End.one_def,Category.id_comp,productMap_projection,Category.comp_id]
  | succ m ih =>
    rw [pow_succ',ih]
    change productMap (F^m : End G) r ≫ productMap F r=productMap (F^(m+1) : End G) r
    rw [productMap_comp]
    simp only [pow_succ',End.mul_def]

theorem skew_power_multiple (G : C) (sigma : Aut G) (psi F : End G)
    (r : ℕ) (hr : 0<r) (hcomm : sigma.hom ≫ psi=psi ≫ sigma.hom)
    (hpower : (psi^r : End G)=F ≫ sigma.hom) (m : ℕ) :
    (skewEnd G sigma psi r)^(r*m)=productMap (F^m : End G) r := by
  rw [pow_mul,skewEnd_pow G sigma psi F r hr hcomm hpower]
  exact productMap_pow G F r m
end Categorical

section Schemes
variable (K I : Type) [Field K] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP K p]
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of K))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of K)))) where
  out _ := inferInstance
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup K I (fun _=>0)
theorem exists_positive_product_power
    (sigma : Aut G) (psi : End G) (r : ℕ) (hr : 0<r)
    (f : ℕ) (hf : 0<f) (b : Bool) (e : Equiv.Perm I)
    (hcomm : sigma.hom ≫ psi=psi ≫ sigma.hom)
    (hpower : (psi^r : End G)=SpecialLinearPolynomialSchemeR8.word K I p f b e ≫ sigma.hom) :
    ∃m t : ℕ,0<m ∧ 0<t ∧
      (skewEnd G sigma psi r)^m=productMap (SpecialLinearPolynomialSchemeR8.power K I p t) r := by
  obtain ⟨m,hm,ht,hperiod⟩ := SpecialLinearPolynomialPeriodR8.exists_positive_power K I p f hf b e
  refine ⟨r*m,f*m,Nat.mul_pos hr hm,ht,?_⟩
  rw [skew_power_multiple G sigma psi (End.of (SpecialLinearPolynomialSchemeR8.word K I p f b e))
    r hr hcomm hpower m,hperiod]
end Schemes
end Feit.SkewProductPolynomialPeriodR8
