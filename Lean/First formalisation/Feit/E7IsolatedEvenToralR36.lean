import Feit.G2SplitOriginalOppositePairR31

/-! The actual split torus supplies universal point formulas, rather than
theta-specific fixedness. The same fixed longest representative has square
in that torus; positive squaring and cancellation make its square trivial.
Finite torus duality then gives the same cubic line and its two actions. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7IsolatedEvenToralR36
open CyclicLiftGeometryR14 CyclicLiftSourceTransportR14 CyclicLiftInflatedSourceR14

theorem original_toral_conditions
    {G Tstar D : Type*} [Group G] [Fintype G] [Group Tstar] [Group D]
    (phi : MulAut G) (L : Subgroup G) (n : G)
    (hL : L.map phi.toMonoidHom = L)
    (hn : n ∈ Subgroup.normalizer (L : Set G))
    (hfix : phi n = n) (hsquare : n ^ 2 ∈ L)
    (hphi : ∀ l : L, phi (l : G) = (l : G) ^ 2)
    (hinv : ∀ l : L, n * (l : G) * n⁻¹ = (l : G)⁻¹)
    (iota : Tstar →* D) (hiota : Function.Injective iota)
    (duality : Tstar ≃* (L →* ℂˣ))
    (s : Tstar) (hs : orderOf (iota s) = 3) :
    n ^ 2 = 1 ∧ orderOf (duality s) = 3 ∧
      (∀ l : L, duality s (lowerAction phi L 1 hL (Subgroup.one_mem _) l) =
        duality s l ^ 2) ∧
      ∀ l : L, duality s (CoinducedAutomorphismTransportR13.subgroupEquiv
        (MulAut.conj n) L L (Subgroup.mem_normalizer_iff_map_conj_eq.mp hn) l) =
          (duality s l)⁻¹ := by
  have hz : (n ^ 2) ^ 2 = n ^ 2 := by
    calc
      (n ^ 2) ^ 2 = phi (n ^ 2) := (hphi ⟨n ^ 2, hsquare⟩).symm
      _ = n ^ 2 := by rw [map_pow, hfix]
  have hn2 : n ^ 2 = 1 := by
    apply mul_left_cancel (a := n ^ 2)
    simpa only [pow_two, mul_one] using hz
  let dualHom : Tstar →* (L →* ℂˣ) := MonoidHom.mk' (fun a => duality a) (by
    intro a b
    apply MonoidHom.ext
    intro l
    change duality (a * b) l = duality a l * duality b l
    exact congrArg (fun z : L →* ℂˣ => z l) (duality.map_mul a b))
  have ho : orderOf (duality s) = 3 :=
    (orderOf_injective dualHom (by intro a b h; exact duality.injective h) s).trans
      ((orderOf_injective iota hiota s).symm.trans hs)
  refine ⟨hn2, ho, ?_, ?_⟩
  · intro l
    have he : lowerAction phi L 1 hL (Subgroup.one_mem _) l = l ^ 2 := by
      apply Subtype.ext
      change action phi (lift phi 1) l = (l : G) ^ 2
      rw [action_lift]
      simpa only [MulAut.mul_apply, MulAut.conj_apply, one_mul, inv_one, mul_one] using hphi l
    rw [he, map_pow]
  · intro l
    have he : CoinducedAutomorphismTransportR13.subgroupEquiv
        (MulAut.conj n) L L (Subgroup.mem_normalizer_iff_map_conj_eq.mp hn) l = l⁻¹ := by
      apply Subtype.ext
      exact hinv l
    rw [he, map_inv]

end Feit.E7IsolatedEvenToralR36
