import Feit.ScalarCommutantDimensionR12
import Feit.ModularInvariantCliffordExtension

/-! The existing actual quotient operators acquire their scalar factor over
the original field whenever their actual self-intertwiner algebra has
dimension one. That dimension is derived from absolute irreducibility in
the eventual field-model application. -/
noncomputable section
namespace Feit.ScalarCliffordExtensionR12
open ModularCyclicExtension ModularInvariantProjective

variable {K A V : Type*} [Field K] [Group A]
  [AddCommGroup V] [Module K V] [Nontrivial V]
  (N : Subgroup A) [N.Normal] (R : Representation K N V)
  (hd : Module.finrank K (Representation.IntertwiningMap R R) = 1)
  (hinv : ∀ a : A, Nonempty (Representation.Equiv R
    (R.comp (conjugationAction N a).toMonoidHom)))

include hd in
theorem implementers_scalar {a : A} {s t : (Module.End K V)ˣ}
    (hs : (a, s) ∈ implementers N R) (ht : (a, t) ∈ implementers N R) :
    ∃ c : Kˣ, s = scalarUnit c * t := by
  have hst := (implementers N R).mul_mem hs ((implementers N R).inv_mem ht)
  have hc : ∀ n : N, Commute (s * t⁻¹) (R.asGroupHom n) := by
    intro n
    have he := hst n
    change R.asGroupHom (conjugationAction N (a * a⁻¹) n) =
      (s * t⁻¹) * R.asGroupHom n * (s * t⁻¹)⁻¹ at he
    simp only [mul_inv_cancel, map_one, MulAut.one_apply] at he
    have hm := congrArg (fun z => z * (s * t⁻¹)) he
    change (s * t⁻¹) * R.asGroupHom n = R.asGroupHom n * (s * t⁻¹)
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using hm.symm
  obtain ⟨c, hc⟩ := ScalarCommutantDimensionR12.scalar_unit_of_finrank_one R hd
    (s * t⁻¹) hc
  refine ⟨c, ?_⟩
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using congrArg (fun z => z * t) hc

include hd in
theorem exists_factor (q r : A ⧸ N) : ∃ c : Kˣ,
    projective N R hinv (representative N q) * projective N R hinv (representative N r) =
      scalarUnit c * projective N R hinv (representative N q * representative N r) := by
  have hm : ((representative N q, projective N R hinv (representative N q)) *
      (representative N r, projective N R hinv (representative N r))) ∈ implementers N R :=
    (implementers N R).mul_mem (projective_implements N R hinv _)
      (projective_implements N R hinv _)
  exact implementers_scalar N R hd hm (projective_implements N R hinv _)

def factor (q r : A ⧸ N) : Kˣ := (exists_factor N R hd hinv q r).choose

theorem factor_representatives (q r : A ⧸ N) :
    projective N R hinv (representative N q) * projective N R hinv (representative N r) =
      scalarUnit (factor N R hd hinv q r) *
        projective N R hinv (representative N q * representative N r) :=
  (exists_factor N R hd hinv q r).choose_spec

theorem projective_mul (a b : A) :
    projective N R hinv a * projective N R hinv b =
      scalarUnit (factor N R hd hinv (QuotientGroup.mk' N a) (QuotientGroup.mk' N b)) *
        projective N R hinv (a * b) := by
  have h := ModularInvariantProjective.factor_normal_multiples N R hinv
    (representative N (QuotientGroup.mk' N a)) (representative N (QuotientGroup.mk' N b))
    (normalPart N a) (normalPart N b) _
    (factor_representatives N R hd hinv (QuotientGroup.mk' N a) (QuotientGroup.mk' N b))
  simpa only [normalPart_factor] using h

theorem factor_one_left (q : A ⧸ N) : factor N R hd hinv 1 q = 1 := by
  apply ModularInvariantProjective.scalarUnit_injective (V := V)
  apply mul_right_cancel (b := projective N R hinv (representative N q))
  simpa using (factor_representatives N R hd hinv 1 q).symm

theorem factor_one_right (q : A ⧸ N) : factor N R hd hinv q 1 = 1 := by
  apply ModularInvariantProjective.scalarUnit_injective (V := V)
  apply mul_right_cancel (b := projective N R hinv (representative N q))
  simpa using (factor_representatives N R hd hinv q 1).symm

def extension : CliffordHom.Extension N R where
  projective a := LinearMap.GeneralLinearGroup.toLinearEquiv (projective N R hinv a)
  factor := factor N R hd hinv
  normalized := ⟨factor_one_left N R hd hinv, factor_one_right N R hd hinv⟩
  mul a b x := by
    change (projective N R hinv a : Module.End K V)
      ((projective N R hinv b : Module.End K V) x) =
        (factor N R hd hinv (QuotientGroup.mk' N a) (QuotientGroup.mk' N b) : K) •
          (projective N R hinv (a * b) : Module.End K V) x
    have h := congrArg Units.val (projective_mul N R hd hinv a b)
    have hx := LinearMap.congr_fun h x
    simpa only [Units.val_mul, scalarUnit_coe, Module.End.mul_apply,
      LinearMap.smul_apply, Module.End.one_apply] using hx
  normal n x := by
    change (projective N R hinv (n : A) : Module.End K V) x = R n x
    rw [projective_normal]
    rfl

end Feit.ScalarCliffordExtensionR12
