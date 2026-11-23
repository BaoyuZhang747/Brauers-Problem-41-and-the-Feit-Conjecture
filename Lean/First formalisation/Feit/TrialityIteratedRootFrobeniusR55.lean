import Feit.E7FiniteFieldClosureObstruction

/-! The original q-map is the iterate of the same prime-field map.
Its root-parameter law follows from the p-power law and q=card(k)=p^f;
no independent q-Frobenius diagram is a premise. Composition is explicit
to avoid ambiguity with pointwise multiplication of homomorphisms. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityIteratedRootFrobeniusR55

variable {G : Type*} [Group G]

/-- Literal iterated composition of the original point endomorphism. -/
def qMap (Fp : G →* G) : ℕ → G →* G
  | 0 => MonoidHom.id G
  | n + 1 => Fp.comp (qMap Fp n)

theorem qMap_apply (Fp : G →* G) (n : ℕ) (g : G) :
    qMap Fp n g = (Fp : G → G)^[n] g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [qMap, MonoidHom.comp_apply, ih, Function.iterate_succ_apply']

variable (k : Type*) [Field k] [Fintype k]
  (x : Fin 6 → AlgebraicClosure k → G)
  (Fp : G →* G) (sigma : AlgebraicClosure k →+* AlgebraicClosure k)
  (p : ℕ) (hscalar : ∀ a, sigma a = a ^ p)
  (hroot : ∀ i t, Fp (x i t) = x i (sigma t))

include hscalar hroot in
theorem qMap_root_power (n : ℕ) (i : Fin 6) (t : AlgebraicClosure k) :
    qMap Fp n (x i t) = x i (t ^ (p ^ n)) := by
  induction n with
  | zero => simp [qMap]
  | succ n ih =>
    rw [qMap, MonoidHom.comp_apply, ih, hroot, hscalar, ← pow_mul, pow_succ]

include hscalar hroot in
/-- The manuscript q-power law, derived for the same original root maps. -/
theorem original_q_root (f : ℕ) (hcard : Nat.card k = p ^ f)
    (i : Fin 6) (t : AlgebraicClosure k) :
    qMap Fp f (x i t) = x i (E7CoordinateLattice.finiteFieldClosureFrobenius k t) := by
  rw [qMap_root_power k x Fp sigma p hscalar hroot,
    E7CoordinateLattice.finiteFieldClosureFrobenius_apply,
    ← Nat.card_eq_fintype_card, hcard]

end Feit.TrialityIteratedRootFrobeniusR55
