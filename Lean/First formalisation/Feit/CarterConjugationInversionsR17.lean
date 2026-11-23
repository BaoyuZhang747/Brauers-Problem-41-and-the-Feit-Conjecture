import Feit.CarterGalleryPositiveRaysR16

/-! The actual length equality of a conjugation factorization forces
inversion containment. Its positive-ray consequence is an intermediate
consumer; no definition or characterization of simple rays is assumed. -/
noncomputable section
namespace Feit.CarterConjugationInversionsR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem right_additive_of_conjugation_length (u v w : D.W)
    (heq : w = u⁻¹ * v * u)
    (hlen : C.coxeter.length w = C.coxeter.length v + 2 * C.coxeter.length u) :
    C.coxeter.length ((u⁻¹ * v) * u) =
      C.coxeter.length (u⁻¹ * v) + C.coxeter.length u := by
  have hfirst := C.coxeter.length_mul_le u⁻¹ v
  have hsecond := C.coxeter.length_mul_le (u⁻¹ * v) u
  rw [C.coxeter.length_inv] at hfirst
  rw [heq] at hlen
  omega

theorem inversion_of_conjugation_length (u v w : D.W)
    (heq : w = u⁻¹ * v * u)
    (hlen : C.coxeter.length w = C.coxeter.length v + 2 * C.coxeter.length u)
    (a : I) (ha : b.IsPos a) (hn : ¬ b.IsPos (C.act u a)) :
    ¬ b.IsPos (C.act w a) := by
  rw [heq]
  exact CarterGalleryRootCertificatesR14.negative_of_additive
    P b C.coxeter C.rootWeyl C.simple_compat (u⁻¹ * v) u
    (right_additive_of_conjugation_length C u v w heq hlen) a ha hn

theorem positive_of_single_ray_inversions
    (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
    (J K : Finset I) (hK : K ⊆ b.support) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (a : I) (ha : a ∈ Gamma C hgeo longest J rho)
    (u v w : D.W) (himage : C.imageSimple u J = K)
    (heq : w = u⁻¹ * v * u)
    (hlen : C.coxeter.length w = C.coxeter.length v + 2 * C.coxeter.length u)
    (hau : b.IsPos (C.act u a))
    (hsingle : ∀ c ∈ Gamma C hgeo longest J rho, b.IsPos c →
      ¬ b.IsPos (C.act w c) → ∃ s : ℚ, 0 < s ∧
        relativeRoot C J c = s • relativeRoot C J a) :
    ∀ c ∈ Gamma C hgeo longest J rho, b.IsPos c → b.IsPos (C.act u c) := by
  intro c hc hp
  by_contra hn
  obtain ⟨s, hs, hscalar⟩ := hsingle c hc hp
    (inversion_of_conjugation_length C u v w heq hlen c hp hn)
  have hnonzero := CarterAdmissibleRelativeRootR15.gamma_relativeRoot_ne_zero
    C hgeo longest J rho a ha
  have hm := congrArg (CarterMovingRootSpanR14.movingEquiv C J u) hscalar
  rw [map_smul, CarterMovingRootSpanR14.movingEquiv_root,
    CarterMovingRootSpanR14.movingEquiv_root, himage] at hm
  have hnew : relativeRoot C K (C.act u a) ≠ 0 := by
    intro hz
    apply hnonzero
    apply (CarterMovingRootSpanR14.movingEquiv C J u).injective
    rw [map_zero, CarterMovingRootSpanR14.movingEquiv_root, himage, hz]
  exact hn ((CarterGalleryPositiveRaysR16.isPos_iff_of_relativeRoot_pos_smul
    C K hK (C.act u a) (C.act u c) s hs hnew hm).mpr hau)

end Feit.CarterConjugationInversionsR17
