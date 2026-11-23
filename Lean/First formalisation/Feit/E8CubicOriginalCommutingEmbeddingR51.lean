import Feit.E8CubicOriginalWeylCentralizerR51
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-! In the literal rational cyclic coordinates K = Q[zeta_30], a map
commuting with the original Weyl element is multiplication by one scalar.
The faithful original rational action therefore constructs, rather than
assumes, the faithful unit embedding of its actual centralizer. The
original cyclic-lattice identification belongs to the source application.
-/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicOriginalCommutingEmbeddingR51

variable {K : Type*} [Field K] [NumberField K]
  [IsCyclotomicExtension {30} ℚ K]

theorem original_commuting_map_scalar (zeta : K) (hzeta : IsPrimitiveRoot zeta 30)
    (f : K →ₗ[ℚ] K) (hcomm : ∀ x, f (zeta * x) = zeta * f x) (x : K) :
    f x = f 1 * x := by
  have hpow (n : ℕ) : f (zeta ^ n) = f 1 * zeta ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', hcomm, ih]
      ring
  have heq : f = LinearMap.mulLeft ℚ (f 1) := by
    apply (hzeta.powerBasis ℚ).basis.ext
    intro i
    rw [PowerBasis.basis_eq_pow, IsPrimitiveRoot.powerBasis_gen]
    exact hpow i.val
  exact LinearMap.congr_fun heq x

theorem exists_original_centralizer_embedding
    {W : Type*} [Group W]
    (a : W →* (K ≃ₗ[ℚ] K)) (hfaithful : Function.Injective a)
    (w : W) (zeta : K) (hzeta : IsPrimitiveRoot zeta 30)
    (hw : ∀ x : K, a w x = zeta * x) :
    ∃ rho : Subgroup.centralizer ({w} : Set W) →* Kˣ,
      Function.Injective rho ∧
      ∀ c : Subgroup.centralizer ({w} : Set W), ∀ x : K,
        a c.val x = (rho c : K) * x := by
  let C := Subgroup.centralizer ({w} : Set W)
  have hcomm (c : C) (x : K) : a c.val (zeta * x) = zeta * a c.val x := by
    have hc := Subgroup.mem_centralizer_singleton_iff.mp c.property
    have he := congrArg (fun u : W => a u x) hc
    simpa only [map_mul, LinearEquiv.mul_apply, hw] using he
  have hscalar (c : C) (x : K) : a c.val x = a c.val 1 * x :=
    original_commuting_map_scalar zeta hzeta (a c.val).toLinearMap (hcomm c) x
  have hnonzero (c : C) : a c.val 1 ≠ 0 := by
    intro h
    have he : a c.val 1 = a c.val 0 := by simpa only [map_zero] using h
    exact one_ne_zero ((a c.val).injective he)
  let rho : C →* Kˣ :=
    { toFun := fun c => Units.mk0 (a c.val 1) (hnonzero c)
      map_one' := by
        apply Units.ext
        change a 1 1 = 1
        simp
      map_mul' := by
        intro c d
        apply Units.ext
        change a (c.val * d.val) 1 = a c.val 1 * a d.val 1
        rw [map_mul, LinearEquiv.mul_apply, hscalar] }
  refine ⟨rho, ?_, hscalar⟩
  intro c d he
  have hval : a c.val 1 = a d.val 1 := congrArg Units.val he
  apply Subtype.ext
  apply hfaithful
  ext x
  rw [hscalar c, hscalar d, hval]

theorem original_centralizer_card_from_cyclic_coordinates
    {W : Type*} [Group W] [Finite W]
    (a : W →* (K ≃ₗ[ℚ] K)) (hfaithful : Function.Injective a)
    (w : W) (hw30 : orderOf w = 30)
    (zeta : K) (hzeta : IsPrimitiveRoot zeta 30)
    (hw : ∀ x : K, a w x = zeta * x) :
    Nat.card (Subgroup.centralizer ({w} : Set W)) = 30 := by
  obtain ⟨rho, hinj, _⟩ := exists_original_centralizer_embedding a hfaithful w zeta hzeta hw
  exact E8CubicOriginalWeylCentralizerR51.original_weyl_centralizer_card w hw30 rho hinj

end Feit.E8CubicOriginalCommutingEmbeddingR51
