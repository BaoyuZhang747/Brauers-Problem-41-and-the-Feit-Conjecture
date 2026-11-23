import Feit.OddDOriginalProjectorConstituentR54

/-! Original EFR4/6 same-packet composition. The actual finite Clifford
subgroup and its base-centre commutator pairing derive the degree bound;
the original Taylor total then saturates it and gives irreducibility on
the entire original projector. Geometry, packet action and the Taylor
identity remain internal original data, never desired outcome premises. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators commutatorElement
namespace Feit.OddDOriginalCliffordSaturationR54
open OddDOriginalSupportSaturationR54

variable {N C P D B Z : Type} [Group N] [Finite N]
  [Fintype C] [Fintype P] [Group D] [MulAction D P]
  [Group B] [Finite B] [Group Z]
  (packet : P → Irr N) (U : C → Subgroup N) (theta : ∀ c, Irr (U c))
  (i : ∀ c, B →* SelectorStabilizerGeometryR2.originalLower (U c) (theta c))
  (z : Z →* Subgroup.center B) (lambda : C → Z →* ℂˣ)
  (hscalar : ∀ c p a,
    ((SourceSelectorCoverR2.betaRepresentation
      (packet p).realization.representation (U c) (theta c)).comp (i c)) (z a : B) =
      (lambda c a : ℂ) • (1 : Module.End ℂ
        (IsotypicStabilizerTraceR2.space
          (packet p).realization.representation (U c) (theta c))))
  (hcomm : ∀ u v : B, ⁅u, v⁆ ∈ Subgroup.center B)
  (hpair : ∀ c (u : B), u ∉ Subgroup.center B →
    ∃ v : B, ∃ a : Z, (z a : B) = ⁅u, v⁆ ∧ lambda c a ≠ 1)
  (d : ℕ) (hindex : (Subgroup.center B).index = d ^ 2)

include hscalar hcomm hpair hindex in
/-- Actual Clifford constituents supply the lower bounds in the original
weighted support calculation; no degree-bound hypothesis is retained. -/
theorem original_dimensions
    (H : Subgroup D) [Fintype H] (c0 : C) (p0 : P)
    (hfree : Function.Injective (fun g : D => g • p0))
    (hpos : 0 < projectorDimension packet U theta c0 p0)
    (hstable : ∀ (h : H) (p : P),
      0 < projectorDimension packet U theta c0 p →
      0 < projectorDimension packet U theta c0 ((h : D) • p))
    (htotal : (∑ q : C × P, projectorDimension packet U theta q.1 q.2) ≤
      Fintype.card H * d) :
    ∀ c p, projectorDimension packet U theta c p =
      if c = c0 ∧ ∃ h : H, (h : D) • p0 = p then d else 0 := by
  apply OddDOriginalSupportSaturationR54.original_dimensions
    packet U theta H c0 p0 d hfree hpos hstable ?_ htotal
  intro c p hp
  exact OddDOriginalProjectorConstituentR54.projector_dimension_lower_bound
    (packet p).realization.representation (U c) (theta c) (i c) z (lambda c)
    hp (hscalar c p) hcomm (hpair c) d hindex

include hscalar hcomm hpair hindex in
/-- Every positive original projector has the saturated constituent degree,
so its whole original stabilizer representation is irreducible. -/
theorem original_projector_irreducible
    (H : Subgroup D) [Fintype H] (c0 : C) (p0 : P)
    (hfree : Function.Injective (fun g : D => g • p0))
    (hpos : 0 < projectorDimension packet U theta c0 p0)
    (hstable : ∀ (h : H) (p : P),
      0 < projectorDimension packet U theta c0 p →
      0 < projectorDimension packet U theta c0 ((h : D) • p))
    (htotal : (∑ q : C × P, projectorDimension packet U theta q.1 q.2) ≤
      Fintype.card H * d)
    (c : C) (p : P) (hp : 0 < projectorDimension packet U theta c p) :
    Representation.IsIrreducible (SourceSelectorCoverR2.betaRepresentation
      (packet p).realization.representation (U c) (theta c)) := by
  classical
  have hs := original_dimensions packet U theta i z lambda hscalar hcomm hpair d hindex
    H c0 p0 hfree hpos hstable htotal c p
  have hd : projectorDimension packet U theta c p = d := by
    split_ifs at hs with h
    · exact hs
    · omega
  exact OddDOriginalProjectorConstituentR54.projector_irreducible_of_dimension
    (packet p).realization.representation (U c) (theta c) (i c) z (lambda c)
    hp (hscalar c p) hcomm (hpair c) d hindex hd

end Feit.OddDOriginalCliffordSaturationR54
