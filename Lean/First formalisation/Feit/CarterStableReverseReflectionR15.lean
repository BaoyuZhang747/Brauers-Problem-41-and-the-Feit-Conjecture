import Feit.CarterOffGammaRawReverseR15
import Feit.CarterArbitraryMovingThetaR15
import Feit.CarterTransportedRhoCompositionR15
import Feit.CoinducedRadicalScalarR12
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Reflect the actual raw reverse on a pair-stabilizing wall. Both induced
carriers use the SAME original parabolic and coefficient space, so their equal
dimensions are derived. No irreducibility of the whole induced space is used.
The case of distinct original standard parabolics remains separate. -/
noncomputable section
open scoped Classical
namespace Feit.CarterStableReverseReflectionR15

theorem scalar_reverse_same_parabolic {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (P : Subgroup G) (rho tau : Representation ℂ P V)
    (A B : Module.End ℂ (G → V)) (c : ℂ) (hc : c ≠ 0)
    (hA : ∀ f : Representation.coindV P.subtype rho,
      A f.val ∈ Representation.coindV P.subtype tau)
    (hB : ∀ g : Representation.coindV P.subtype tau,
      B g.val ∈ Representation.coindV P.subtype rho)
    (hleft : ∀ f : Representation.coindV P.subtype rho, B (A f.val) = c • f.val) :
    ∀ g : Representation.coindV P.subtype tau, A (B g.val) = c • g.val := by
  let F := LinearMap.codRestrict (Representation.coindV P.subtype tau)
    (A.comp (Representation.coindV P.subtype rho).subtype) hA
  let R := LinearMap.codRestrict (Representation.coindV P.subtype rho)
    (B.comp (Representation.coindV P.subtype tau).subtype) hB
  have hl (f : Representation.coindV P.subtype rho) : R (F f) = c • f :=
    Subtype.ext (hleft f)
  have hinj : Function.Injective F := by
    intro x y hxy
    apply smul_right_injective (Representation.coindV P.subtype rho) hc
    exact (hl x).symm.trans ((congrArg R hxy).trans (hl y))
  have hdim : Module.finrank ℂ (Representation.coindV P.subtype rho) =
      Module.finrank ℂ (Representation.coindV P.subtype tau) := by
    have hcast : (Module.finrank ℂ (Representation.coindV P.subtype rho) : ℂ) =
        (Module.finrank ℂ (Representation.coindV P.subtype tau) : ℂ) := by
      rw [CoinducedRadicalScalarR12.finrank_coind,
        CoinducedRadicalScalarR12.finrank_coind]
    exact_mod_cast hcast
  have hsur : Function.Surjective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  intro g
  obtain ⟨f, rfl⟩ := hsur g
  have hr : F (R (F f)) = c • F f := by rw [hl, map_smul]
  exact congrArg Subtype.val hr

theorem forward_levi_mem {G : Type*} [Group G] [Finite G]
    (L : Subgroup G) (n : G)
    (hn : ∀ l : L, (MulAut.conj n⁻¹) (l : G) ∈ L) :
    ∀ l : L, (MulAut.conj (n⁻¹)⁻¹) (l : G) ∈ L := by
  let f : L → L := fun l => ⟨(MulAut.conj n⁻¹) (l : G), hn l⟩
  have hi : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    exact (MulAut.conj n⁻¹).injective (congrArg Subtype.val hxy)
  have hs : Function.Surjective f := Finite.surjective_of_injective hi
  intro l
  obtain ⟨k, hk⟩ := hs l
  have hk' : (MulAut.conj n⁻¹) (k : G) = (l : G) := congrArg Subtype.val hk
  rw [← hk']
  simpa only [MulAut.conj_apply, inv_inv, mul_assoc, mul_inv_cancel_left,
    inv_mul_cancel_left, mul_inv_cancel, mul_one] using k.property

open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 RadicalAverageTranslationR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem stable_reflection (hgeo : LeviGeometry C) (J : Finset I)
    (hJ : J ⊆ b.support) (n : G)
    (hn : ∀ l : C.levi J, (MulAut.conj n⁻¹) (l : G) ∈ C.levi J)
    {d : ℕ} (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (c : ℂ) (hc : c ≠ 0)
    (hraw : ∀ f : inducedSpace C hgeo J hJ rho,
      theta (K := ℂ) (C.radical b J) n⁻¹
        (theta (K := ℂ) (C.radical b J) n f.val) = c • f.val) :
    ∀ g : inducedSpace C hgeo J hJ (transportedRho C J J n hn rho),
      theta (K := ℂ) (C.radical b J) n
        (theta (K := ℂ) (C.radical b J) n⁻¹ g.val) = c • g.val := by
  apply scalar_reverse_same_parabolic (C.parabolic b J)
    (inflated C hgeo J hJ rho)
    (inflated C hgeo J hJ (transportedRho C J J n hn rho))
    (theta (K := ℂ) (C.radical b J) n)
    (theta (K := ℂ) (C.radical b J) n⁻¹) c hc ?_ ?_ hraw
  · intro f
    have hf : f.val ∈ standardInducedSpace C (standardGeometry C hgeo) J hJ rho := by
      rw [standardInducedSpace_eq]
      exact f.property
    have hm := CarterArbitraryMovingThetaR15.full_theta_mem C
      (standardGeometry C hgeo) J J hJ hJ n hn rho ⟨f.val, hf⟩
    rw [standardInducedSpace_eq] at hm
    exact hm
  · intro g
    have hi := forward_levi_mem (C.levi J) n hn
    have hg : g.val ∈ standardInducedSpace C (standardGeometry C hgeo) J hJ
        (transportedRho C J J n hn rho) := by
      rw [standardInducedSpace_eq]
      exact g.property
    have hm := CarterArbitraryMovingThetaR15.full_theta_mem C
      (standardGeometry C hgeo) J J hJ hJ n⁻¹ hi
      (transportedRho C J J n hn rho) ⟨g.val, hg⟩
    rw [standardInducedSpace_eq,
      CarterTransportedRhoCompositionR15.transportedRho_inverse] at hm
    exact hm

theorem stable_off_gamma_opposite (hgeo : LeviGeometry C)
    (longest : SubsystemLongestChoices C)
    (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo)
      (standardLongest C longest))
    (hunramified : FixedBaseUnramifiedRawReverse C (standardGeometry C hgeo)
      (standardLongest C longest))
    (hequal : FixedBaseEqualDegreeRawReverse C (standardGeometry C hgeo)
      (standardLongest C longest))
    (J : Finset I) (hJ : J ⊆ b.support) (a : I) (ha : a ∈ b.support) (haJ : a ∉ J)
    {d : ℕ} (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (hirr : Representation.IsIrreducible rho) (hcusp : Cuspidal C J rho)
    (hoff : a ∉ Gamma C hgeo longest J rho)
    (hpair : pairStabilizes C J rho (wall C longest b J a)) :
    ∃ hn : ∀ l : C.levi J,
        (MulAut.conj (C.representative (wall C longest b J a))⁻¹) (l : G) ∈ C.levi J,
      ∀ g : inducedSpace C hgeo J hJ
          (transportedRho C J J (C.representative (wall C longest b J a)) hn rho),
        theta (K := ℂ) (C.radical b J) (C.representative (wall C longest b J a))
          (theta (K := ℂ) (C.radical b J) (C.representative (wall C longest b J a))⁻¹ g.val) =
          (Nat.card (C.inversionU (wall C longest b J a)) : ℂ)⁻¹ • g.val := by
  obtain ⟨hn, _hchar⟩ := hpair.2
  have hn' : ∀ l : C.levi J,
      (MulAut.conj (C.representative (wall C longest b J a))⁻¹) (l : G) ∈ C.levi J := by
    intro l
    simpa only [MulAut.conj_apply, inv_inv] using hn l
  refine ⟨hn', ?_⟩
  apply stable_reflection C hgeo J hJ (C.representative (wall C longest b J a)) hn' rho
  · exact inv_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  · exact raw_off_gamma_reverse C hgeo longest htwo hunramified hequal
      J J hJ hJ a ha haJ d rho hirr hcusp hoff hpair.1

end Feit.CarterStableReverseReflectionR15
