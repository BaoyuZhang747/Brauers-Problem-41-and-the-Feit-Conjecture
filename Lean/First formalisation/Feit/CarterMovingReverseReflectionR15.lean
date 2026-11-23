import Feit.CarterParabolicCardinalityR15
import Feit.CarterStableReverseReflectionR15

/-! Reflect the raw scalar composition on different original parabolics.
Their equal dimensions are derived from the actual root/subgroup cardinality
proof. Both literal theta landing maps and the inverse transported rho are
constructed, without irreducibility of the whole induced space. -/
noncomputable section
namespace Feit.CarterMovingReverseReflectionR15

theorem scalar_reverse_equal_card {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (P Q : Subgroup G) (hcard : Nat.card P = Nat.card Q)
    (rho : Representation ℂ P V) (tau : Representation ℂ Q V)
    (A B : Module.End ℂ (G → V)) (c : ℂ) (hc : c ≠ 0)
    (hA : ∀ f : Representation.coindV P.subtype rho,
      A f.val ∈ Representation.coindV Q.subtype tau)
    (hB : ∀ g : Representation.coindV Q.subtype tau,
      B g.val ∈ Representation.coindV P.subtype rho)
    (hleft : ∀ f : Representation.coindV P.subtype rho, B (A f.val) = c • f.val) :
    ∀ g : Representation.coindV Q.subtype tau, A (B g.val) = c • g.val := by
  let F := LinearMap.codRestrict (Representation.coindV Q.subtype tau)
    (A.comp (Representation.coindV P.subtype rho).subtype) hA
  let R := LinearMap.codRestrict (Representation.coindV P.subtype rho)
    (B.comp (Representation.coindV Q.subtype tau).subtype) hB
  have hl (f : Representation.coindV P.subtype rho) : R (F f) = c • f :=
    Subtype.ext (hleft f)
  have hinj : Function.Injective F := by
    intro x y hxy
    apply smul_right_injective (Representation.coindV P.subtype rho) hc
    exact (hl x).symm.trans ((congrArg R hxy).trans (hl y))
  have hdim : Module.finrank ℂ (Representation.coindV P.subtype rho) =
      Module.finrank ℂ (Representation.coindV Q.subtype tau) := by
    have hcast : (Module.finrank ℂ (Representation.coindV P.subtype rho) : ℂ) =
        (Module.finrank ℂ (Representation.coindV Q.subtype tau) : ℂ) := by
      rw [CoinducedRadicalScalarR12.finrank_coind,
        CoinducedRadicalScalarR12.finrank_coind, hcard]
    exact_mod_cast hcast
  have hsur : Function.Surjective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  intro g
  obtain ⟨f, rfl⟩ := hsur g
  have hr : F (R (F f)) = c • F f := by rw [hl, map_smul]
  exact congrArg Subtype.val hr

open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterArbitraryMovingThetaR15 RadicalAverageTranslationR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem moving_reflection {p : ℕ} (hBN : SplitBNAxioms C p)
    (hroot : RootTransporterCorrespondence C) (hproduct : ReducedWordProduct C)
    (hgeo : StandardLeviSplits C) (J K : Finset I)
    (hJ : J ⊆ b.support) (hK : K ⊆ b.support)
    (w : D.W) (hw : C.imageSimple w J = K) (a : D.N)
    (ha : QuotientGroup.mk' (D.B.subgroupOf D.N) a = w) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ)) (c : ℂ) (hc : c ≠ 0)
    (hraw : ∀ f : standardInducedSpace C hgeo J hJ rho,
      theta (K := ℂ) (C.radical b J) (a : G)⁻¹
        (theta (K := ℂ) (C.radical b K) (a : G) f.val) = c • f.val) :
    ∀ g : standardInducedSpace C hgeo K hK
        (transportedRho C J K (a : G) (inverse_levi_mem C hBN hroot J K w hw a ha) rho),
      theta (K := ℂ) (C.radical b K) (a : G)
        (theta (K := ℂ) (C.radical b J) (a : G)⁻¹ g.val) = c • g.val := by
  let hn := inverse_levi_mem C hBN hroot J K w hw a ha
  have hinv : C.imageSimple w⁻¹ K = J := by
    rw [← hw]
    exact CarterLongestConjugationR15.imageSimple_inv C w J
  have hqa : QuotientGroup.mk' (D.B.subgroupOf D.N) a⁻¹ = w⁻¹ := by rw [map_inv, ha]
  have hi : ∀ l : C.levi J, (MulAut.conj ((a : G)⁻¹)⁻¹) (l : G) ∈ C.levi K := by
    simpa only [Subgroup.coe_inv] using
      (inverse_levi_mem C hBN hroot K J w⁻¹ hinv a⁻¹ hqa)
  apply scalar_reverse_equal_card (C.parabolic b J) (C.parabolic b K)
    (CarterParabolicCardinalityR15.parabolic_card_eq C hBN hroot hproduct hgeo
      J K hJ hK w hw)
    (standardInflated C hgeo J hJ rho)
    (standardInflated C hgeo K hK (transportedRho C J K (a : G) hn rho))
    (theta (K := ℂ) (C.radical b K) (a : G))
    (theta (K := ℂ) (C.radical b J) (a : G)⁻¹) c hc ?_ ?_ hraw
  · exact fun f => full_theta_mem C hgeo J K hJ hK (a : G) hn rho f
  · intro g
    have hm := full_theta_mem C hgeo K J hK hJ (a : G)⁻¹ hi
      (transportedRho C J K (a : G) hn rho) g
    rw [CarterTransportedRhoCompositionR15.transportedRho_inverse] at hm
    exact hm

end Feit.CarterMovingReverseReflectionR15
