import Feit.CarterCoefficientUnitOverR16
import Feit.CoinducedAutomorphismSupportR24
import Feit.CharacterFieldProjectorR12

/-! The actual middle-Levi rational source gives an invertible exceptional
intertwiner. Rational realization, absolute irreducibility and the original
unique-cuspidal character recognition are the precise background boundary.
The same coefficient map is extended and transported to the prescribed
complex source. Projection covariance is deduced from the genuine Levi
decomposition and preservation of its three subgroups. No Hecke permutation
or rational finite-order extension is supplied or asserted. -/
noncomputable section
namespace Feit.F4MiddleLeviRationalSourceR30
open Representation
open CoinducedAutomorphismTransportR13 (subgroupEquiv subgroupEquiv_val)

section Source
variable {H : Type*} [Group H] [Finite H] {d : ℕ}
  (rhoQ : Representation ℚ H (Fin d → ℚ))
  (rho : Representation ℂ H (Fin d → ℂ))
  [hirr : IsIrreducible (coordinateScalarExtension (algebraMap ℚ ℂ) rhoQ)]
  (e : Representation.Equiv (coordinateScalarExtension (algebraMap ℚ ℂ) rhoQ) rho)
  (a : MulAut H) (hchar : ∀ l, rho.character (a l) = rho.character l)

include hchar hirr in
theorem exists_source_intertwiner :
    ∃ TQ : (Fin d → ℚ) ≃ₗ[ℚ] (Fin d → ℚ),
    ∃ T : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ),
      (∀ l v, TQ (rhoQ l v) = rhoQ (a l) (TQ v)) ∧
      T = e.toLinearEquiv.symm.trans
        ((coordinateEquivScalarExtension (algebraMap ℚ ℂ) TQ).trans e.toLinearEquiv) ∧
      ∀ l v, T (rho l v) = rho (a l) (T v) := by
  have hc : (coordinateScalarExtension (algebraMap ℚ ℂ) rhoQ).character =
      (coordinateScalarExtension (algebraMap ℚ ℂ) (rhoQ.comp a.toMonoidHom)).character := by
    funext l
    exact (congrFun (Representation.char_iso e) l).trans
      ((hchar l).symm.trans (congrFun (Representation.char_iso e) (a l)).symm)
  obtain ⟨eQ⟩ := coefficientEquiv_of_complex_character_eq
    (algebraMap ℚ ℂ) rhoQ (rhoQ.comp a.toMonoidHom) hc
  let T0 := coordinateEquivScalarExtension (algebraMap ℚ ℂ) eQ.toLinearEquiv
  have hC (l : H) (v : Fin d → ℂ) :
      T0 (coordinateScalarExtension (algebraMap ℚ ℂ) rhoQ l v) =
        coordinateScalarExtension (algebraMap ℚ ℂ) rhoQ (a l) (T0 v) := by
    have hQ : eQ.toLinearMap * rhoQ l = rhoQ (a l) * eQ.toLinearMap :=
      eQ.isIntertwining' l
    have hm := congrArg (coordinateEndScalarExtension (algebraMap ℚ ℂ)) hQ
    rw [map_mul, map_mul] at hm
    exact congrArg (fun A : Module.End ℂ (Fin d → ℂ) => A v) hm
  refine ⟨eQ.toLinearEquiv, e.toLinearEquiv.symm.trans (T0.trans e.toLinearEquiv),
    (fun l v => LinearMap.congr_fun (eQ.isIntertwining' l) v), rfl, ?_⟩
  intro l v
  change e (T0 (e.symm (rho l v))) = rho (a l) (e (T0 (e.symm v)))
  have hi : e.symm (rho l v) =
      coordinateScalarExtension (algebraMap ℚ ℂ) rhoQ l (e.symm v) :=
    LinearMap.congr_fun (e.symm.isIntertwining' l) v
  have ho (w : Fin d → ℂ) :
      e (coordinateScalarExtension (algebraMap ℚ ℂ) rhoQ (a l) w) = rho (a l) (e w) :=
    LinearMap.congr_fun (e.isIntertwining' (a l)) w
  rw [hi, hC, ho]

end Source

section Original
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (hgeo : StandardLeviSplits C) (J : Finset I) (hJ : J ⊆ b.support)
  (a : MulAut G)
  (hP : (C.parabolic b J).map a.toMonoidHom = C.parabolic b J)
  (hL : (C.levi J).map a.toMonoidHom = C.levi J)
  (hU : ∀ x ∈ C.radical b J, a x ∈ C.radical b J)

include hU in
theorem original_projection_covariance (x : C.parabolic b J) :
    (hgeo.full J hJ).projection
      (subgroupEquiv a (C.parabolic b J) (C.parabolic b J) hP x) =
    subgroupEquiv a (C.levi J) (C.levi J) hL ((hgeo.full J hJ).projection x) := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full J hJ).normal
  exact ParabolicLeviProjectionR13.projection_natural
    (C.parabolic b J) (C.levi J) (C.radical b J)
    le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
    (C.parabolic b J) (C.levi J) (C.radical b J)
    le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
    a.toMonoidHom
    (fun x hx => by rw [← hP]; exact ⟨x, hx, rfl⟩)
    (fun x hx => by rw [← hL]; exact ⟨x, hx, rfl⟩) hU x

variable {d : ℕ} (rhoQ : Representation ℚ (C.levi J) (Fin d → ℚ))
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  [hirr : IsIrreducible (coordinateScalarExtension (algebraMap ℚ ℂ) rhoQ)]
  (e : Representation.Equiv (coordinateScalarExtension (algebraMap ℚ ℂ) rhoQ) rho)
  (hchar : ∀ l, rho.character (subgroupEquiv a (C.levi J) (C.levi J) hL l) =
    rho.character l)

include hU hchar hirr in
theorem exists_original_inflated_intertwiner :
    ∃ TQ : (Fin d → ℚ) ≃ₗ[ℚ] (Fin d → ℚ),
    ∃ T : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ),
      (∀ l v, TQ (rhoQ l v) =
        rhoQ (subgroupEquiv a (C.levi J) (C.levi J) hL l) (TQ v)) ∧
      T = e.toLinearEquiv.symm.trans
        ((coordinateEquivScalarExtension (algebraMap ℚ ℂ) TQ).trans e.toLinearEquiv) ∧
      ∀ (x : C.parabolic b J) v,
        T (standardInflated C hgeo J hJ rho x v) =
          standardInflated C hgeo J hJ rho
            (subgroupEquiv a (C.parabolic b J) (C.parabolic b J) hP x) (T v) := by
  obtain ⟨TQ, T, hQ, hmodel, hT⟩ := exists_source_intertwiner rhoQ rho e
    (subgroupEquiv a (C.levi J) (C.levi J) hL) hchar
  refine ⟨TQ, T, hQ, hmodel, ?_⟩
  intro x v
  change T (rho ((hgeo.full J hJ).projection x) v) =
    rho ((hgeo.full J hJ).projection
      (subgroupEquiv a (C.parabolic b J) (C.parabolic b J) hP x)) (T v)
  rw [original_projection_covariance C hgeo J hJ a hP hL hU]
  exact hT _ _

end Original
end Feit.F4MiddleLeviRationalSourceR30
