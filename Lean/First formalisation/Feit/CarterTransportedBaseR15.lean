import Feit.CarterSplitRootCarrierR14

/-! Actual transport of a root-pairing base by its own automorphism.
The base axioms, height and positivity are proved from the root/coroot maps.
No transported base, positive-root covariance or Gamma identity is assumed. -/
noncomputable section
open scoped Classical BigOperators

namespace Feit.CarterTransportedBaseR15

variable {I X Y : Type*} [AddCommGroup X] [Module ℚ X]
  [AddCommGroup Y] [Module ℚ Y] {P : RootPairing I ℚ X Y}

private theorem linearIndepOn_transport (v : I → X) (e : Equiv.Perm I)
    (L : X ≃ₗ[ℚ] X) (hL : ∀ i, L (v i) = v (e i)) (s : Finset I)
    (hs : LinearIndepOn ℚ v (s : Set I)) :
    LinearIndepOn ℚ v (s.map e.toEmbedding : Set I) := by
  rw [Finset.coe_map]
  apply LinearIndepOn.image_of_comp e v
  have h := hs.map_injOn L.toLinearMap L.injective.injOn
  have heq : (L.toLinearMap ∘ v) = v ∘ e := funext hL
  rw [heq] at h
  exact h

private theorem closure_transport (v : I → X) (e : Equiv.Perm I)
    (L : X ≃ₗ[ℚ] X) (hL : ∀ i, L (v i) = v (e i)) (s : Finset I)
    {x : X} (hx : x ∈ AddSubmonoid.closure (v '' (s : Set I))) :
    L x ∈ AddSubmonoid.closure (v '' (s.map e.toEmbedding : Set I)) := by
  refine AddSubmonoid.closure_induction ?_ ?_ ?_ hx
  · rintro _ ⟨i, hi, rfl⟩
    rw [hL]
    exact AddSubmonoid.subset_closure ⟨e i, by simpa using hi, rfl⟩
  · simpa only [map_zero] using
      (AddSubmonoid.zero_mem (AddSubmonoid.closure (v '' (s.map e.toEmbedding : Set I))))
  · intro x y _ _ hx hy
    simpa only [map_add] using AddSubmonoid.add_mem _ hx hy

theorem weight_root (e : RootPairing.Aut P) (i : I) :
    RootPairing.Equiv.weightEquiv P P e (P.root i) = P.root (e.indexEquiv i) :=
  RootPairing.Hom.root_weightMap_apply P P i e.toHom

theorem forward_coroot (e : RootPairing.Aut P) (i : I) :
    (RootPairing.Equiv.coweightEquiv P P e).symm (P.coroot i) =
      P.coroot (e.indexEquiv i) := by
  apply (RootPairing.Equiv.coweightEquiv P P e).injective
  rw [LinearEquiv.apply_symm_apply]
  simpa only [RootPairing.Equiv.coweightEquiv_apply, Equiv.symm_apply_apply] using
    (RootPairing.Hom.coroot_coweightMap_apply P P (e.indexEquiv i) e.toHom).symm

/-- Transport of an arbitrary actual base, not merely the fixed coordinate base. -/
def transport (e : RootPairing.Aut P) (base : P.Base) : P.Base where
  support := base.support.map e.indexEquiv.toEmbedding
  linearIndepOn_root := linearIndepOn_transport P.root e.indexEquiv
    (RootPairing.Equiv.weightEquiv P P e) (weight_root e) _ base.linearIndepOn_root
  linearIndepOn_coroot := linearIndepOn_transport P.coroot e.indexEquiv
    (RootPairing.Equiv.coweightEquiv P P e).symm (forward_coroot e) _
      base.linearIndepOn_coroot
  root_mem_or_neg_mem i := by
    rcases base.root_mem_or_neg_mem (e.indexEquiv.symm i) with h | h
    · left
      simpa only [weight_root, Equiv.apply_symm_apply] using
        closure_transport P.root e.indexEquiv (RootPairing.Equiv.weightEquiv P P e)
          (weight_root e) base.support h
    · right
      simpa only [map_neg, weight_root, Equiv.apply_symm_apply] using
        closure_transport P.root e.indexEquiv (RootPairing.Equiv.weightEquiv P P e)
          (weight_root e) base.support h
  coroot_mem_or_neg_mem i := by
    rcases base.coroot_mem_or_neg_mem (e.indexEquiv.symm i) with h | h
    · left
      simpa only [forward_coroot, Equiv.apply_symm_apply] using
        closure_transport P.coroot e.indexEquiv (RootPairing.Equiv.coweightEquiv P P e).symm
          (forward_coroot e) base.support h
    · right
      simpa only [map_neg, forward_coroot, Equiv.apply_symm_apply] using
        closure_transport P.coroot e.indexEquiv (RootPairing.Equiv.coweightEquiv P P e).symm
          (forward_coroot e) base.support h

theorem transport_support (e : RootPairing.Aut P) (base : P.Base) :
    (transport e base).support = base.support.map e.indexEquiv.toEmbedding := rfl

theorem transport_height (e : RootPairing.Aut P) (base : P.Base) (i : I) :
    (transport e base).height (e.indexEquiv i) = base.height i := by
  obtain ⟨f, _hf, _hsign, heq⟩ := base.exists_root_eq_sum_int i
  have hm : P.root (e.indexEquiv i) =
      ∑ j ∈ (transport e base).support, f (e.indexEquiv.symm j) • P.root j := by
    change P.root (e.indexEquiv i) =
      ∑ j ∈ base.support.map e.indexEquiv.toEmbedding, f (e.indexEquiv.symm j) • P.root j
    simpa only [Finset.sum_map, Equiv.coe_toEmbedding, Equiv.symm_apply_apply,
      map_sum, map_zsmul, weight_root] using
      congrArg (RootPairing.Equiv.weightEquiv P P e) heq
  rw [RootPairing.Base.height_eq_sum hm, RootPairing.Base.height_eq_sum heq]
  change (∑ j ∈ base.support.map e.indexEquiv.toEmbedding, f (e.indexEquiv.symm j)) = _
  simp only [Finset.sum_map, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]

theorem transport_isPos (e : RootPairing.Aut P) (base : P.Base) (i : I) :
    (transport e base).IsPos (e.indexEquiv i) ↔ base.IsPos i := by
  simp only [RootPairing.Base.IsPos, transport_height]

open CarterSplitRootCarrierR14
variable {G : Type*} [Group G] [Fintype G] [Fintype I]
  [P.IsCrystallographic] [P.IsReduced] {b : P.Base} {D : BNSubgroups G}

/-- The SAME quotient Weyl action used by the Carter root-coordinate carrier. -/
def movedBase (C : RootCoordinates P b D) (w : D.W) (base : P.Base) : P.Base :=
  transport (C.rootWeyl w).val base

theorem movedBase_support (C : RootCoordinates P b D) (w : D.W) (base : P.Base) :
    (movedBase C w base).support = base.support.map (C.act w).toEmbedding := rfl

theorem movedBase_height (C : RootCoordinates P b D) (w : D.W) (base : P.Base) (i : I) :
    (movedBase C w base).height (C.act w i) = base.height i :=
  transport_height (C.rootWeyl w).val base i

theorem movedBase_isPos (C : RootCoordinates P b D) (w : D.W) (base : P.Base) (i : I) :
    (movedBase C w base).IsPos (C.act w i) ↔ base.IsPos i :=
  transport_isPos (C.rootWeyl w).val base i

end Feit.CarterTransportedBaseR15
