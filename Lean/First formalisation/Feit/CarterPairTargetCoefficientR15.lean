import Feit.CarterPairCoefficientR15
import Feit.CyclicLiftTargetScalarPowerR15

/-! The original Carter pair constructs the source coefficient and its power
normalization. The SAME chosen extension then constructs the normalized
target coefficient and its comparison root of unity on the original carrier.
No coefficient unit, covariance, normalized power or scalar is supplied. -/
noncomputable section
namespace Feit.CarterPairTargetCoefficientR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CyclicLiftGeometryR14 (lift)
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (action lowerHom)
open CyclicLiftInflatedSourceR14 (lowerAction)
open CyclicLiftCoefficientComparisonR15
open CarterCoefficientIntertwinerR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  {d : ℕ} (J : Finset I) (ρ : Representation ℂ (C.levi J) (Fin d → ℂ))
  [Representation.IsIrreducible ρ]
  (phi : MulAut G) (n : G)
  (hL : (C.levi J).map phi.toMonoidHom = C.levi J)
  (hn : n ∈ Subgroup.normalizer (C.levi J : Set G))
  (Ξ : Representation ℂ (carrier phi (C.levi J) n) (Fin d → ℂ))
  (hext : ∀ l : C.levi J, Ξ (lowerHom phi (C.levi J) n l) = ρ l)
  (P0 U Q0 W : Subgroup G)
  (hLP : C.levi J ≤ P0) (hUP : U ≤ P0) (hdis : C.levi J ⊓ U = ⊥)
  (hfactor : ∀ q : P0, ∃ l : C.levi J, ∃ u : U, (q : G) = l * u)
  [(U.subgroupOf P0).Normal]
  (hLQ : C.levi J ≤ Q0) (hWQ : W ≤ Q0) (hdis' : C.levi J ⊓ W = ⊥)
  (hfactor' : ∀ q : Q0, ∃ l : C.levi J, ∃ u : W, (q : G) = l * u)
  [(W.subgroupOf Q0).Normal]
  (hPQ : P0.map (action phi (lift phi n)).toMonoidHom = Q0)
  (hUW : ∀ x ∈ U, action phi (lift phi n) x ∈ W)
  (w : D.W) (hpair : pairStabilizes C J ρ w)

local notation "t" => C.representative w
local notation "ht" => CarterPairCoefficientR15.representative_mem_normalizer C hBN hroot J ρ w hpair
local notation "act" => action phi (lift phi n)

include hBN hroot hL hn hext hPQ hUW hpair in
theorem exists_normalized_target (m : ℕ) (hw : w ^ m = 1) :
    ∃ T S : (Module.End ℂ (Fin d → ℂ))ˣ, ∃ c : ℂˣ,
      ∃ hT : ∀ (l : C.levi J) (v : Fin d → ℂ),
        T.val (ρ (inverseLeviAction (C.levi J) (t) (ht) l) v) = ρ l (T.val v),
      ∃ hS : ∀ (l : C.levi J) (v : Fin d → ℂ),
        S.val (ρ (inverseLeviAction (C.levi J) ((act) (t))
          (moved_normalizer phi (C.levi J) n hL hn (t) (ht)) l) v) = ρ l (S.val v),
      T ^ m = ρ.asGroupHom
        ⟨(t) ^ m, CarterRepresentativeDefectR15.power_mem_levi C J w m hw⟩ ∧
      c ^ m = 1 ∧
      S ^ m = ρ.asGroupHom (lowerAction phi (C.levi J) n hL hn
        ⟨(t) ^ m, CarterRepresentativeDefectR15.power_mem_levi C J w m hw⟩) ∧
      movedUnit phi (C.levi J) n Ξ T = CyclicIrreducibleExtension.scalarUnit c * S ∧
      CyclicLiftCoefficientCarrierR15.movedMap phi (C.levi J) n hL hn Ξ ρ hext
        P0 U Q0 W hLP hUP hdis hfactor hLQ hWQ hdis' hfactor' hPQ hUW (t) (ht) T.val hT =
      (c : ℂ) • coefficientThetaMap Q0 (C.levi J) W hLQ hWQ hdis' hfactor' ρ
        ((act) (t)) (moved_normalizer phi (C.levi J) n hL hn (t) (ht)) S.val hS := by
  obtain ⟨T, hT, hTm⟩ := CarterPairCoefficientR15.exists_normalized_unit
    C hBN hroot J ρ w hpair m hw
  obtain ⟨S, c, hS, hcm, hSm, hc, hop⟩ :=
    CyclicLiftTargetScalarPowerR15.exists_normalized_target_root_scalar
      phi (C.levi J) n hL hn Ξ ρ hext P0 U Q0 W hLP hUP hdis hfactor
      hLQ hWQ hdis' hfactor' hPQ hUW (t) (ht) T hT m
      (CarterRepresentativeDefectR15.power_mem_levi C J w m hw) hTm
  exact ⟨T, S, c, hT, hS, hTm, hcm, hSm, hc, hop⟩

end Feit.CarterPairTargetCoefficientR15
