import Feit.TypeAProjectiveDiagonalEmbeddingR8
import Feit.SourceFiniteFieldConventionR5

/-! One common integral scalar from an equality of projective diagonal
root powers. The root order is derived from the SAME supplied psi and its
specified positive complex root. No blockwise scalar or toral comparison
is supplied as an additional premise. -/
noncomputable section
open scoped Classical
namespace Feit.ProjectiveRootNumeratorR11
open Matrix ProjectiveDiagonalCentralizerR6

/-- The SAME-psi root has precisely the prescribed positive order. -/
theorem order_of_source_root (L : Type*) [Field L] (p h : ℕ) (hh : 0<h)
    (psi : SourceFiniteFieldConventionR5.Convention L p) (xi : Lˣ)
    (hxi : (psi xi).val = SignedComplexRootsR4.root (h : ℤ)) :
    orderOf xi = h := by
  let chi : Lˣ →* ℂˣ := (PrimeToRootConventionR4.primeToRoots p ℂˣ).subtype.comp
    psi.toMonoidHom
  have hi : Function.Injective chi := Subtype.val_injective.comp psi.injective
  have he : chi xi = SignedComplexRootsR4.root (h : ℤ) := hxi
  calc
    orderOf xi = orderOf (chi xi) := (orderOf_injective chi hi xi).symm
    _ = h := by
      rw [he,SignedComplexRootsR4.order (h : ℤ) (by exact_mod_cast hh.ne'),
        Int.natAbs_natCast]

/-- A projective equality has one constant across the entire diagonal. -/
theorem common_constant (I L : Type*) [Fintype I] [DecidableEq I] [Field L]
    (i₀ : I) (h : ℕ) (xi : Lˣ) (horder : orderOf xi = h) (a b : I → ℤ)
    (heq : ProjGenLinGroup.mk (diagonalUnit L I (fun i=>xi^a i)) =
      ProjGenLinGroup.mk (diagonalUnit L I (fun i=>xi^b i))) :
    ∃ c : ℤ, ∃ z : I → ℤ, ∀ i, a i-b i = (h : ℤ)*z i+c := by
  obtain ⟨s,hs⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp heq
  have he (i : I) : xi^a i*s = xi^b i := by
    apply Units.ext
    have hi := congrArg (fun g : GeneralLinearGroup I L=>g.val i i) hs
    simpa only [Units.val_mul,diagonalUnit,GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply,Matrix.diagonal_mul_diagonal,Matrix.diagonal_apply_eq] using hi
  have hratio (i : I) : xi^(a i-b i) = s⁻¹ := by
    rw [zpow_sub,←he i]
    simp [div_eq_mul_inv,mul_comm,mul_left_comm]
  have hd (i : I) : ∃ z : ℤ, a i-b i = (h : ℤ)*z+(a i₀-b i₀) := by
    have hm : a i₀-b i₀ ≡ a i-b i [ZMOD (h : ℤ)] := by
      simpa only [horder] using
        (zpow_eq_zpow_iff_modEq.mp ((hratio i₀).trans (hratio i).symm))
    obtain ⟨z,hz⟩ := Int.modEq_iff_add_fac.mp hm
    exact ⟨z,by omega⟩
  choose z hz using hd
  exact ⟨a i₀-b i₀,z,hz⟩

end Feit.ProjectiveRootNumeratorR11
