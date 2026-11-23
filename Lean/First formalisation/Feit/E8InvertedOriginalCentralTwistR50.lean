import Feit.E8InvertedOriginalSourceFixityR50

/-! Original E8 inverted-split I3, before the corrected-lift fixity theorem.
Central duality is used only as a homomorphism with its published covariance
on the SAME finite Levi. The period and the two concrete epsilon actions
are derived from the SAME parameter s and the original Weyl/Frobenius data.
No choice of a replacement character or precomputed fixed lambda occurs. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E8InvertedOriginalCentralTwistR50

open CyclicLiftInflatedSourceR14 (lowerAction)

variable {G U : Type*} [Group G] [Fintype G] [Group U]
  (phi : MulAut G) (L : Subgroup G) (n : G)
  (hL : L.map phi.toMonoidHom = L)
  (hn : n ∈ Subgroup.normalizer (L : Set G))
  (duality : U →* (L →* ℂˣ)) (s : U)

/-- Transport the actual parameter period through central duality. -/
theorem original_twist_period (m : ℕ) (hs : s ^ m = 1) :
    duality s ^ m = 1 := by
  apply MonoidHom.ext
  intro l
  have h := congrArg (fun f : L →* ℂˣ => f l) (congrArg duality hs)
  simpa only [map_pow, map_one, MonoidHom.pow_apply, MonoidHom.one_apply] using h

/-- Positive Frobenius on the same parameter gives its actual lower action. -/
theorem original_twist_positive_field
    (p : ℕ) (sigma : U →* U) (hsigma : sigma s = s ^ p)
    (hcow : ∀ u : U, ∀ l : L,
      duality (sigma u) l = duality u (lowerAction phi L 1 hL (Subgroup.one_mem _) l)) :
    ∀ l : L, duality s (lowerAction phi L 1 hL (Subgroup.one_mem _) l) = duality s l ^ p := by
  intro l
  rw [← hcow, hsigma, map_pow]
  rfl

/-- The Levi longest element fixes a central parameter; the ambient longest
inverts it. Apply covariance only after computing their SAME product action. -/
theorem original_twist_opposition
    (w0 wI : MulAut U) (hambient : w0 s = s⁻¹) (hlevi : wI s = s)
    (hcow : ∀ u : U, ∀ l : L,
      duality ((w0 * wI) u) l = duality u
        (CoinducedAutomorphismTransportR13.subgroupEquiv (MulAut.conj n) L L
          (Subgroup.mem_normalizer_iff_map_conj_eq.mp hn) l)) :
    ∀ l : L, duality s
      (CoinducedAutomorphismTransportR13.subgroupEquiv (MulAut.conj n) L L
        (Subgroup.mem_normalizer_iff_map_conj_eq.mp hn) l) = (duality s l)⁻¹ := by
  intro l
  rw [← hcow, MulAut.mul_apply, hlevi, hambient, map_inv]
  rfl

#check original_twist_period
#check original_twist_positive_field
#check original_twist_opposition
end Feit.E8InvertedOriginalCentralTwistR50
