import Feit.OddDOriginalTotalWeightsR55

/-! Literal enriched indices for odd_d_equal_cusps.tex334-347.
Each index is a geometric base pair together with an actually occurring
irreducible of its SAME rho|N U/theta projector. The fibre coordinates and
forward transport are constructed, rather than supplied as an equivalence
or an occurrence assertion. Actual subgroup maps and theta transport remain
INTERNAL geometry. This does not yet identify N-orbits or derive their
cardinality. In particular no cyclic quotient hypothesis is imposed on the
possibly C2 x C2 regular-embedding quotient (manuscript150-164). -/
noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalEnrichedIndicesR55
open IsotypicStabilizerTraceR2

variable {G Pair : Type} [Group G] [Finite G]
  (N : Subgroup G) [N.Normal] (rho : Irr G)
  (U B : Pair → Subgroup N) (theta : ∀ p, Irr (U p))
  (j : ∀ p, B p →* stabilizer (U p) (theta p))

/-- The actual occurring characters of the literal projector at one pair. -/
abbrev Occurring (p : Pair) :=
  {eta : Irr (B p) // characterInnerProduct (eta : B p → ℂ)
    (Representation.character
      ((representation (rho.realization.representation.comp N.subtype)
        (U p) (theta p)).comp (j p))) ≠ 0}

/-- The original enriched objects before passing to N-conjugacy classes. -/
abbrev Index := (p : Pair) × Occurring N rho U B theta j p

/-- The fibre is the literal occurring-character set, with no chosen or
assumed population equivalence. -/
def fiberCoordinates (p : Pair) :
    {x : Index N rho U B theta j // x.1 = p} ≃
      Occurring N rho U B theta j p where
  toFun := by
    rintro ⟨⟨q, eta⟩, hq⟩
    cases hq
    exact eta
  invFun eta := ⟨⟨p, eta⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨q, eta⟩, hq⟩
    cases hq
    rfl
  right_inv _ := rfl

variable [MulAction G Pair]
  (eU : ∀ (g : G) (p : Pair), U p ≃* U (g • p))
  (eB : ∀ (g : G) (p : Pair), B p ≃* B (g • p))
  (hU : ∀ g p (u : U p), (eU g p u : N) = (MulAut.conjNormal g) (u : N))
  (hJ : ∀ g p (b : B p), inclusion (U (g • p)) (theta (g • p))
    (j (g • p) (eB g p b)) =
      (MulAut.conjNormal g) (inclusion (U p) (theta p) (j p b)))
  (htheta : ∀ g p (u : U p), theta (g • p) (eU g p u) = theta p u)

/-- Forward transport is inverse pullback on the SAME occurring character.
The inverse uses the same subgroup equivalence. Both occurrence proofs are
derived from the actual rho|N projector pairing transport. -/
def forward (g : G) (p : Pair) :
    Occurring N rho U B theta j p ≃ Occurring N rho U B theta j (g • p) where
  toFun eta := ⟨VirtualFiberProduct.pullbackIrr (eB g p).symm eta.val, by
    have hp := OddDOriginalTotalWeightsR55.total_pairing_transport
      N rho (U p) (U (g • p)) (theta p) (theta (g • p)) g
      (eU g p) (eB g p) (j p) (j (g • p)) (hU g p) (hJ g p) (htheta g p)
      eta.val (VirtualFiberProduct.pullbackIrr (eB g p).symm eta.val)
      (by intro b; simp only [VirtualFiberProduct.pullbackIrr_apply,
        MulEquiv.symm_apply_apply])
    exact hp.trans_ne eta.property⟩
  invFun eta := ⟨VirtualFiberProduct.pullbackIrr (eB g p) eta.val, by
    have hp := OddDOriginalTotalWeightsR55.total_pairing_transport
      N rho (U p) (U (g • p)) (theta p) (theta (g • p)) g
      (eU g p) (eB g p) (j p) (j (g • p)) (hU g p) (hJ g p) (htheta g p)
      (VirtualFiberProduct.pullbackIrr (eB g p) eta.val) eta.val
      (by intro b; simp only [VirtualFiberProduct.pullbackIrr_apply])
    exact hp.symm.trans_ne eta.property⟩
  left_inv eta := by
    apply Subtype.ext
    apply Irr.ext
    intro b
    simp only [VirtualFiberProduct.pullbackIrr_apply, MulEquiv.symm_apply_apply]
  right_inv eta := by
    apply Subtype.ext
    apply Irr.ext
    intro b
    simp only [VirtualFiberProduct.pullbackIrr_apply, MulEquiv.apply_symm_apply]

/-- The actual forward value convention, not a newly chosen trace. -/
theorem forward_apply (g : G) (p : Pair) (eta : Occurring N rho U B theta j p)
    (b : B p) :
    (forward N rho U B theta j eU eB hU hJ htheta g p eta).val (eB g p b) = eta.val b := by
  change VirtualFiberProduct.pullbackIrr (eB g p).symm eta.val (eB g p b) = _
  simp only [VirtualFiberProduct.pullbackIrr_apply, MulEquiv.symm_apply_apply]

/-- Transport the literal enriched object together with its geometric pair. -/
def move (g : G) (x : Index N rho U B theta j) : Index N rho U B theta j :=
  ⟨g • x.1, forward N rho U B theta j eU eB hU hJ htheta g x.1 x.2⟩

theorem move_base (g : G) (x : Index N rho U B theta j) :
    (move N rho U B theta j eU eB hU hJ htheta g x).1 = g • x.1 := rfl

theorem move_character (g : G) (x : Index N rho U B theta j) (b : B x.1) :
    (move N rho U B theta j eU eB hU hJ htheta g x).2.val (eB g x.1 b) = x.2.val b :=
  forward_apply N rho U B theta j eU eB hU hJ htheta g x.1 x.2 b

/-- The constructed coordinates of the transported object are exactly the
transported occurring character; no occurrence/coordinate outcome is input. -/
theorem coordinates_move (g : G) (p : Pair) (eta : Occurring N rho U B theta j p) :
    fiberCoordinates N rho U B theta j (g • p)
      ⟨move N rho U B theta j eU eB hU hJ htheta g ⟨p, eta⟩, rfl⟩ =
    forward N rho U B theta j eU eB hU hJ htheta g p eta := rfl

end Feit.OddDOriginalEnrichedIndicesR55
