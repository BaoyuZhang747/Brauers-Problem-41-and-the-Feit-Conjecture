import Feit.TrialityTrivialKernelFixedCellsR56
import Feit.TwistedHarishChandraCommutantR28

/-! Apply the SAME original pinned representatives to every actual Borel double
coset. The precise published Bruhat decomposition is the explicit background
input. Positive prime-field fixedness and full-End commutation are derived,
with the actual arbitrary source intertwiner retained. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityTrivialPinnedCellsR56
open Representation CoinductionSupport
open CoinducedDoubleCosetDecompositionR16 TwistedHarishChandraCommutantR28

variable {A W Q : Type*} [Group A]
  (D : CosetMinimumSource W Q) (F sigma gamma : A →* A) (f : ℕ)
  (hF : ∀ x, F x = gamma (sigma^[f] x))
  (hcomm : Function.Commute F sigma) (hbij : Function.Bijective sigma)
  (lift : W → A) (hprime : ∀ w, sigma (lift w) = lift w)
  (hgraph : ∀ w, gamma (lift w) = lift (D.graphW w))
  [Fintype (SkewFixedPoints.fixedSubgroup F)]
variable (P : Subgroup (SkewFixedPoints.fixedSubgroup F))

/-- Select a fixed representative for each actual cell from ordinary Bruhat
coverage. No independent chosen-representative or fixedness premise. -/
theorem fixed_representatives
    (hBruhat : ∀ g : SkewFixedPoints.fixedSubgroup F, ∃ q : Q,
      ∃ hq : D.graphQ q = q, ∃ p r : P,
        g = (p : SkewFixedPoints.fixedSubgroup F) *
          representative D F sigma gamma f hF lift hprime hgraph q hq *
            (r : SkewFixedPoints.fixedSubgroup F)) : ∃ rep : Cell P → (SkewFixedPoints.fixedSubgroup F),
    (∀ c, cellOf P (rep c) = c) ∧ (∀ c, (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) (rep c) = rep c) := by
  classical
  have h (c : Cell P) : ∃ v : (SkewFixedPoints.fixedSubgroup F), cellOf P v = c ∧ (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) v = v := by
    obtain ⟨q, hq, p, r, hg⟩ := hBruhat c.out
    refine ⟨(representative D F sigma gamma f hF lift hprime hgraph q hq), ?_, representative_fixed D F sigma gamma f hF lift hprime hgraph
      hcomm hbij q hq⟩
    have hc : cellOf P c.out = cellOf P ((representative D F sigma gamma f hF lift hprime hgraph q hq)) :=
      (cell_eq_iff P c.out ((representative D F sigma gamma f hF lift hprime hgraph q hq))).mpr ⟨p, r, hg⟩
    exact hc.symm.trans (Quotient.out_eq c)
  choose rep hcell hfixed using h
  exact ⟨rep, hcell, hfixed⟩

/-- Actual positive-Fp commutation on the literal trivial induced source. -/
theorem fixed_point_commutes
    (hBruhat : ∀ g : SkewFixedPoints.fixedSubgroup F, ∃ q : Q,
      ∃ hq : D.graphQ q = q, ∃ p r : P,
        g = (p : SkewFixedPoints.fixedSubgroup F) *
          representative D F sigma gamma f hF lift hprime hgraph q hq *
            (r : SkewFixedPoints.fixedSubgroup F))
    (hP : P.map ((CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij)).toMonoidHom = P) (T : (Fin 1 → ℂ) ≃ₗ[ℂ] (Fin 1 → ℂ))
    (B : IntertwiningMap (coind P.subtype (Representation.trivial ℂ P (Fin 1 → ℂ)))
      (coind P.subtype (Representation.trivial ℂ P (Fin 1 → ℂ)))) :
    Commute (CoinducedAutomorphismSupportR24.transportUnit ((CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij)) P hP
      (Representation.trivial ℂ P (Fin 1 → ℂ)) T (by intros; rfl)).val B.toLinearMap := by
  obtain ⟨rep, hcell, hfixed⟩ := fixed_representatives D F sigma gamma f hF hcomm hbij
    lift hprime hgraph P hBruhat
  apply LinearMap.ext
  intro x
  exact TrialityTrivialKernelFixedCellsR56.commutes P ((CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij)) hP T rep hcell hfixed B x

end Feit.TrialityTrivialPinnedCellsR56
