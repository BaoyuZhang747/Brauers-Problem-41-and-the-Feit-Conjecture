import Feit.OddDOriginalEnrichedActionR55

/-! Actual fixed enriched indices give the character covariance used by
OddDOriginalEnrichedCaseBOrbitR54. Central rational scalars fixing the
geometric base also fix the SAME enriched index. The subgroup in the outer
group is literally B.map N.subtype and its character is the same trace
under that inclusion equivalence. No stabilizer covariance, enriched
fixation, sign, count or transitivity is an input. Actual base geometry,
Clifford/volume data and the later orbit/count identification remain INTERNAL. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalEnrichedStabilizerR55
open IsotypicStabilizerTraceR2 OddDOriginalEnrichedIndicesR55

variable {G Pair : Type} [Group G] [Finite G]
  (N : Subgroup G) [N.Normal] (rho : Irr G)
  (U B : Pair → Subgroup N) (theta : ∀ p, Irr (U p))
  (j : ∀ p, B p →* stabilizer (U p) (theta p))

private theorem equal_index_value (x y : Index N rho U B theta j) (h : x = y)
    (b : B x.1) (c : B y.1) (hbc : (b : N) = (c : N)) :
    x.2.val b = y.2.val c := by
  cases h
  have he : b = c := Subtype.ext hbc
  cases he
  rfl

private theorem index_eq (x y : Index N rho U B theta j)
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

/-- Fixedness of the literal enriched object derives the SAME trace law. -/
theorem stabilizer_covariance (x : Index N rho U B theta j) :
    letI := OddDOriginalEnrichedActionR55.action N rho U B theta j eU eB hU hJ htheta hB
    ∀ g ∈ MulAction.stabilizer G x, ∀ b : B x.1,
      ∃ c : B x.1, (c : N) = MulAut.conjNormal g (b : N) ∧
        x.2.val c = x.2.val b := by
  letI := OddDOriginalEnrichedActionR55.action N rho U B theta j eU eB hU hJ htheta hB
  intro g hg b
  have hx : g • x = x := hg
  have hp : g • x.1 = x.1 := congrArg Sigma.fst hx
  let c : B x.1 := ⟨(eB g x.1 b : N), by
    exact Eq.mp (congrArg (fun p => (eB g x.1 b : N) ∈ B p) hp)
      (eB g x.1 b).property⟩
  refine ⟨c, hB g x.1 b, ?_⟩
  have he := equal_index_value N rho U B theta j (g • x) x hx
    (eB g x.1 b) c rfl
  exact he.symm.trans
    (OddDOriginalEnrichedActionR55.action_character N rho U B theta j
      eU eB hU hJ htheta hB g x b)

/-- Central elements need only fix the actual geometric base. -/
theorem central_fixed (x : Index N rho U B theta j) (t : G)
    (ht : t ∈ Subgroup.center G) (hp : t • x.1 = x.1) :
    letI := OddDOriginalEnrichedActionR55.action N rho U B theta j eU eB hU hJ htheta hB
    t • x = x := by
  letI := OddDOriginalEnrichedActionR55.action N rho U B theta j eU eB hU hJ htheta hB
  apply index_eq N rho U B theta j _ _ hp
  intro b c hbc
  let a : B x.1 := (eB t x.1).symm b
  have hab : eB t x.1 a = b := (eB t x.1).apply_symm_apply b
  have hconj : MulAut.conjNormal t (a : N) = (a : N) := by
    apply Subtype.ext
    have hc : Commute t ((a : N) : G) :=
      (Subgroup.mem_center_iff.mp ht ((a : N) : G)).symm
    change t * ((a : N) : G) * t⁻¹ = ((a : N) : G)
    rw [hc.eq]
    simp only [mul_assoc, mul_inv_cancel, mul_one]
  have hac : a = c := by
    apply Subtype.ext
    have hv := hB t x.1 a
    rw [hab, hconj] at hv
    exact hv.symm.trans hbc
  calc
    (t • x).2.val b = x.2.val a := by
      simpa only [hab] using
        OddDOriginalEnrichedActionR55.action_character N rho U B theta j
          eU eB hU hJ htheta hB t x a
    _ = x.2.val c := congrArg (fun z : B x.1 => x.2.val z) hac

/-- The actual subgroup in G carries the same irreducible trace. -/
def ambientCharacter (x : Index N rho U B theta j) : Irr ((B x.1).map N.subtype) :=
  VirtualFiberProduct.pullbackIrr
    ((B x.1).equivMapOfInjective N.subtype Subtype.coe_injective).symm x.2.val

/-- Exact ordinary-character covariance on the subgroup required by the
retained case-B sign/count theorem; no character is chosen anew. -/
theorem ambient_covariance (x : Index N rho U B theta j) :
    letI := OddDOriginalEnrichedActionR55.action N rho U B theta j eU eB hU hJ htheta hB
    ∀ g ∈ MulAction.stabilizer G x, ∀ b : (B x.1).map N.subtype,
      ∃ c : (B x.1).map N.subtype,
        (c : G) = g * (b : G) * g⁻¹ ∧
        (ambientCharacter N rho U B theta j x).realization.character c =
          (ambientCharacter N rho U B theta j x).realization.character b := by
  letI := OddDOriginalEnrichedActionR55.action N rho U B theta j eU eB hU hJ htheta hB
  intro g hg b
  let e := (B x.1).equivMapOfInjective N.subtype Subtype.coe_injective
  obtain ⟨c, hc, htrace⟩ := stabilizer_covariance N rho U B theta j
    eU eB hU hJ htheta hB x g hg (e.symm b)
  have he : ((e.symm b : N) : G) = (b : G) := by
    change (e (e.symm b) : G) = (b : G)
    exact congrArg (fun z : (B x.1).map N.subtype => (z : G)) (e.apply_symm_apply b)
  refine ⟨e c, ?_, ?_⟩
  · change ((c : N) : G) = g * (b : G) * g⁻¹
    have h := congrArg (fun z : N => (z : G)) hc
    simpa only [MulAut.conjNormal_apply, he] using h
  · simp only [Irr.realization_character]
    change VirtualFiberProduct.pullbackIrr e.symm x.2.val (e c) =
      VirtualFiberProduct.pullbackIrr e.symm x.2.val b
    simpa only [VirtualFiberProduct.pullbackIrr_apply, MulEquiv.symm_apply_apply] using htrace

end Feit.OddDOriginalEnrichedStabilizerR55
