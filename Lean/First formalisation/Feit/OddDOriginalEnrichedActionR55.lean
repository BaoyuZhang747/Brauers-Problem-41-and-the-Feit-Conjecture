import Feit.OddDOriginalEnrichedIndicesR55

/-! The actual group action on the SAME enriched occurring indices in
odd_d_equal_cusps.tex334-347. Its laws are derived from actual conjugation
on the B-subgroups; no coherence law or action on enriched objects is input.
The projector, occurring characters and forward maps are the retained literal
ones. Geometric pair/subgroup/label population and the later N-orbit/count
identification remain INTERNAL, including the possible C2 x C2 boundary. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalEnrichedActionR55
open IsotypicStabilizerTraceR2 OddDOriginalEnrichedIndicesR55

variable {G Pair : Type} [Group G] [Finite G]
  (N : Subgroup G) [N.Normal] (rho : Irr G)
  (U B : Pair → Subgroup N) (theta : ∀ p, Irr (U p))
  (j : ∀ p, B p →* stabilizer (U p) (theta p))

private theorem index_ext (x y : Index N rho U B theta j)
    (hp : x.1 = y.1)
    (hc : ∀ (b : B x.1) (c : B y.1), (b : N) = (c : N) →
      x.2.val b = y.2.val c) : x = y := by
  rcases x with ⟨p, eta⟩
  rcases y with ⟨q, xi⟩
  dsimp only at hp
  cases hp
  have he : eta = xi := by
    apply Subtype.ext
    apply Irr.ext
    intro b
    exact hc b b rfl
  exact congrArg (fun e : Occurring N rho U B theta j p =>
    (⟨p, e⟩ : Index N rho U B theta j)) he

variable [MulAction G Pair]
  (eU : ∀ (g : G) (p : Pair), U p ≃* U (g • p))
  (eB : ∀ (g : G) (p : Pair), B p ≃* B (g • p))
  (hU : ∀ g p (u : U p), (eU g p u : N) = (MulAut.conjNormal g) (u : N))
  (hJ : ∀ g p (b : B p), inclusion (U (g • p)) (theta (g • p))
    (j (g • p) (eB g p b)) =
      (MulAut.conjNormal g) (inclusion (U p) (theta p) (j p b)))
  (htheta : ∀ g p (u : U p), theta (g • p) (eU g p u) = theta p u)
  (hB : ∀ g p (b : B p), (eB g p b : N) = (MulAut.conjNormal g) (b : N))

include hB in
/-- The identity law follows from literal subgroup conjugation. -/
theorem move_one (x : Index N rho U B theta j) :
    move N rho U B theta j eU eB hU hJ htheta 1 x = x := by
  apply index_ext N rho U B theta j _ _ (one_smul G x.1)
  intro b c hbc
  let a : B x.1 := (eB 1 x.1).symm b
  have hab : eB 1 x.1 a = b := (eB 1 x.1).apply_symm_apply b
  have hone : MulAut.conjNormal (1 : G) (a : N) = (a : N) :=
    congrArg (fun e : MulAut N => e (a : N))
      (map_one (MulAut.conjNormal : G →* MulAut N))
  have hac : a = c := by
    apply Subtype.ext
    have hv := hB 1 x.1 a
    rw [hab, hone] at hv
    exact hv.symm.trans hbc
  change (forward N rho U B theta j eU eB hU hJ htheta 1 x.1 x.2).val b = _
  calc
    _ = x.2.val a := by
      simpa only [hab] using
        forward_apply N rho U B theta j eU eB hU hJ htheta 1 x.1 x.2 a
    _ = x.2.val c := congrArg (fun z : B x.1 => x.2.val z) hac

include hB in
/-- Composition is forced by the SAME ambient conjugation on B. -/
theorem move_mul (g h : G) (x : Index N rho U B theta j) :
    move N rho U B theta j eU eB hU hJ htheta (g * h) x =
      move N rho U B theta j eU eB hU hJ htheta g
        (move N rho U B theta j eU eB hU hJ htheta h x) := by
  apply index_ext N rho U B theta j _ _ (mul_smul g h x.1)
  intro b c hbc
  let a : B x.1 := (eB (g * h) x.1).symm b
  have hab : eB (g * h) x.1 a = b := (eB (g * h) x.1).apply_symm_apply b
  have hconj : MulAut.conjNormal (g * h) (a : N) =
      MulAut.conjNormal g (MulAut.conjNormal h (a : N)) :=
    congrArg (fun e : MulAut N => e (a : N))
      (map_mul (MulAut.conjNormal : G →* MulAut N) g h)
  have hec : eB g (h • x.1) (eB h x.1 a) = c := by
    apply Subtype.ext
    calc
      (eB g (h • x.1) (eB h x.1 a) : N) =
          MulAut.conjNormal g (eB h x.1 a : N) := hB g (h • x.1) _
      _ = MulAut.conjNormal g (MulAut.conjNormal h (a : N)) :=
        congrArg (MulAut.conjNormal g) (hB h x.1 a)
      _ = MulAut.conjNormal (g * h) (a : N) := hconj.symm
      _ = (b : N) := (hB (g * h) x.1 a).symm.trans
        (congrArg (fun z : B ((g * h) • x.1) => (z : N)) hab)
      _ = (c : N) := hbc
  change (forward N rho U B theta j eU eB hU hJ htheta (g * h) x.1 x.2).val b =
    (forward N rho U B theta j eU eB hU hJ htheta g (h • x.1)
      (forward N rho U B theta j eU eB hU hJ htheta h x.1 x.2)).val c
  calc
    _ = x.2.val a := by
      simpa only [hab] using
        forward_apply N rho U B theta j eU eB hU hJ htheta (g * h) x.1 x.2 a
    _ = (forward N rho U B theta j eU eB hU hJ htheta h x.1 x.2).val
        (eB h x.1 a) :=
      (forward_apply N rho U B theta j eU eB hU hJ htheta h x.1 x.2 a).symm
    _ = _ := by
      simpa only [hec] using
        (forward_apply N rho U B theta j eU eB hU hJ htheta g (h • x.1)
          (forward N rho U B theta j eU eB hU hJ htheta h x.1 x.2)
          (eB h x.1 a)).symm

/-- The action uses exactly the already constructed forward map. -/
def action : MulAction G (Index N rho U B theta j) where
  smul := move N rho U B theta j eU eB hU hJ htheta
  one_smul := move_one N rho U B theta j eU eB hU hJ htheta hB
  mul_smul := move_mul N rho U B theta j eU eB hU hJ htheta hB

theorem action_base (g : G) (x : Index N rho U B theta j) :
    letI := action N rho U B theta j eU eB hU hJ htheta hB
    (g • x).1 = g • x.1 := rfl

/-- Forward evaluation retains the same occurring character. -/
theorem action_character (g : G) (x : Index N rho U B theta j) (b : B x.1) :
    letI := action N rho U B theta j eU eB hU hJ htheta hB
    (g • x).2.val (eB g x.1 b) = x.2.val b :=
  move_character N rho U B theta j eU eB hU hJ htheta g x b

end Feit.OddDOriginalEnrichedActionR55
