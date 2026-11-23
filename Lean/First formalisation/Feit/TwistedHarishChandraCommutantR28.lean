import Feit.CommutingFixedRestrictionR12
import Feit.CoinducedAutomorphismSupportR24
import Feit.HeckeTwoCellScalarR16

/-! Lemma 4.12: fixed pinned representatives and centrality on the literal
coinduced carrier. The two source records below are explicit cited E1/E2/U
data, not constructed algebraic-group foundations. Their interpretation is
the original Coxeter cosets/length/graph action and the full unipotent
Harish-Chandra support presentation (Digne--Michel 3.2.1, Adams--He section 2,
Geck--Malle 3.2.5, Carter 10.1.3--10.1.5). Neither record mentions Xi, the
induced automorphism operator, a constituent, or its desired extension.
Fixedness of the minimum and lift, support preservation, scalar one, and
centrality are deductions. The original carrier identifications remain U. -/
noncomputable section
open scoped Classical
namespace Feit.TwistedHarishChandraCommutantR28
open Representation CoxeterHeckePresentationR2
open CarterCoefficientSupportSpaceR16 CoinducedAutomorphismTransportR13

/-- The precise background minimum theorem and graph action on actual
W/W_I. The carrier/quotient/length identifications are explicit external U. -/
structure CosetMinimumSource (W Q : Type*) where
  coset : W → Q
  length : W → ℕ
  graphW : Equiv.Perm W
  graphQ : Equiv.Perm Q
  graph_coset : ∀ w, coset (graphW w) = graphQ (coset w)
  graph_length : ∀ w, length (graphW w) = length w
  unique_minimum : ∀ q, ∃! w, coset w = q ∧
    ∀ v, coset v = q → length w ≤ length v

variable {W Q : Type*} (D : CosetMinimumSource W Q)

def minimum (q : Q) : W := Classical.choose (D.unique_minimum q)

theorem minimum_spec (q : Q) : D.coset (minimum D q) = q ∧
    ∀ v, D.coset v = q → D.length (minimum D q) ≤ D.length v :=
  (Classical.choose_spec (D.unique_minimum q)).1

/-- A fixed coset has fixed minimum, by length preservation and uniqueness. -/
theorem minimum_fixed (q : Q) (hq : D.graphQ q = q) :
    D.graphW (minimum D q) = minimum D q := by
  apply (Classical.choose_spec (D.unique_minimum q)).2
  constructor
  · rw [D.graph_coset, (minimum_spec D q).1, hq]
  · intro v hv
    have hback : D.coset (D.graphW.symm v) = q := by
      apply D.graphQ.injective
      rw [← D.graph_coset, D.graphW.apply_symm_apply, hv, hq]
    have hm := (minimum_spec D q).2 (D.graphW.symm v) hback
    have hl := D.graph_length (D.graphW.symm v)
    rw [D.graphW.apply_symm_apply] at hl
    rw [D.graph_length, hl]
    exact hm

section Pinned
variable {A : Type*} [Group A]
  (F sigma gamma : A →* A) (f : ℕ)
  (hF : ∀ x, F x = gamma (sigma^[f] x))
  (lift : W → A)
  (hprime : ∀ w, sigma (lift w) = lift w)
  (hgraph : ∀ w, gamma (lift w) = lift (D.graphW w))

include hF hprime hgraph in
/-- The prime-field pinned section at a fixed minimum lies in the actual
fixed subgroup of F=gamma F_p^f. No rational representative is assumed. -/
theorem lift_mem_fixed (q : Q) (hq : D.graphQ q = q) :
    lift (minimum D q) ∈ SkewFixedPoints.fixedSubgroup F := by
  have hp : ∀ n : ℕ, sigma^[n] (lift (minimum D q)) = lift (minimum D q) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hprime]
  change F (lift (minimum D q)) = lift (minimum D q)
  rw [hF, hp, hgraph, minimum_fixed D q hq]

def representative (q : Q) (hq : D.graphQ q = q) :
    SkewFixedPoints.fixedSubgroup F :=
  ⟨lift (minimum D q), lift_mem_fixed D F sigma gamma f hF lift hprime hgraph q hq⟩

/-- The automorphism is the actual restriction of F_p, with no order=f
assumption. Its value on the same constructed representative is fixed. -/
theorem representative_fixed (hcomm : Function.Commute F sigma)
    (hbij : Function.Bijective sigma) (q : Q) (hq : D.graphQ q = q) :
    CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij
        (representative D F sigma gamma f hF lift hprime hgraph q hq) =
      representative D F sigma gamma f hF lift hprime hgraph q hq := by
  apply Subtype.ext
  exact hprime (minimum D q)
end Pinned

section Support
variable {S V I BIdx : Type*} [Group S] [Fintype S]
  [AddCommGroup V] [Module ℂ V]
  (P : Subgroup S) (rho : Representation ℂ P V) (n : I → S)

local notation "R" => Representation.coind P.subtype rho
local notation "CP" => Representation.coindV P.subtype rho

/-- Universal background on the original unipotent cuspidal induction.
The exact support representatives and normalized generator words refer to
the SAME literal coinduced action; no field operator occurs in this record. -/
structure SupportPresentation where
  generator : I → IntertwiningMap R R
  support_line : ∀ i, supportSpace P rho (n i) =
    Submodule.span ℂ {generator i}
  parameter : I → ℚ
  parameter_gt_one : ∀ i, 1 < parameter i
  independent : ∀ i, LinearIndependent ℂ ![(generator i).toLinearMap, (1 : Module.End ℂ CP)]
  quadratic : ∀ i, (generator i).toLinearMap * (generator i).toLinearMap =
    ((parameter i : ℂ) - 1) • (generator i).toLinearMap + (parameter i : ℂ) • 1
  basis : Module.Basis BIdx ℂ (IntertwiningMap R R)
  words : BIdx → List I
  basis_word : ∀ j, (basis j).toLinearMap =
    word (fun i => (generator i).toLinearMap) (words j)

variable (H : SupportPresentation (BIdx := BIdx) P rho n)
  (phi : MulAut S) (hP : P.map phi.toMonoidHom = P)
  (T : V ≃ₗ[ℂ] V)
  (hT : ∀ (p : P) (v : V), T (rho p v) =
    rho (subgroupEquiv phi P P hP p) (T v))

local notation "E" => Representation.Equiv.toLinearEquiv
  (CoinducedCoefficientTransportR13.equiv phi P P hP rho rho T hT)

theorem generator_commutes (hn : ∀ i, phi (n i) = n i) (i : I) (x : CP) :
    E (H.generator i x) = H.generator i (E x) := by
  let B := CoinducedAutomorphismSupportR24.conjugate phi P hP rho T hT (H.generator i)
  have hgen : H.generator i ∈ supportSpace P rho (n i) := by
    rw [H.support_line]
    exact Submodule.mem_span_singleton_self _
  have hB : B ∈ supportSpace P rho (n i) :=
    CoinducedAutomorphismSupportR24.conjugate_fixed_support phi P hP rho T hT
      (n i) (hn i) (H.generator i) hgen
  rw [H.support_line] at hB
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hB
  have hconj : (E).conjAlgEquiv ℂ (H.generator i).toLinearMap = B.toLinearMap := by
    apply LinearMap.ext
    intro v
    rfl
  have hline : ∃ c : ℂ, (E).conjAlgEquiv ℂ (H.generator i).toLinearMap =
      c • (H.generator i).toLinearMap := by
    refine ⟨c, ?_⟩
    rw [hconj]
    exact congrArg (fun b : IntertwiningMap R R => b.toLinearMap) hc.symm
  have hq0 : (H.parameter i : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (lt_trans (by norm_num : (0 : ℚ) < 1) (H.parameter_gt_one i)))
  have hq1 : (H.parameter i : ℂ) ≠ 1 := by
    exact_mod_cast (ne_of_gt (H.parameter_gt_one i))
  have heq := HeckeTwoCellScalarR16.transported_eq ((E).conjAlgEquiv ℂ).toAlgHom
    (H.generator i).toLinearMap (H.generator i).toLinearMap (H.independent i)
    (H.parameter i : ℂ) hq0 hq1 (H.quadratic i) (H.quadratic i) hline
  have hv := congrArg (fun a : Module.End ℂ CP => a (E x)) heq
  change E (H.generator i ((E).symm (E x))) = H.generator i (E x) at hv
  simpa only [(E).symm_apply_apply] using hv

include H in
/-- Word generation of the FULL background algebra converts fixed simple
operators into centrality of the actual induced automorphism. -/
theorem commutes (hn : ∀ i, phi (n i) = n i)
    (a : IntertwiningMap R R) (x : CP) : E (a x) = a (E x) := by
  have hw (l : List I) (v : CP) :
      E (word (fun i => (H.generator i).toLinearMap) l v) =
        word (fun i => (H.generator i).toLinearMap) l (E v) := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [word_cons, Module.End.mul_apply, Module.End.mul_apply]
      change E (H.generator i (word (fun i => (H.generator i).toLinearMap) l v)) = _
      rw [generator_commutes P rho n H phi hP T hT hn, ih]
      rfl
  let u : IntertwiningMap R R →ₗ[ℂ] CP :=
    { toFun := fun a => E (a x)
      map_add' := fun a b => (E).map_add _ _
      map_smul' := fun c a => (E).map_smul _ _ }
  let v : IntertwiningMap R R →ₗ[ℂ] CP :=
    { toFun := fun a => a (E x)
      map_add' := fun a b => rfl
      map_smul' := fun c a => rfl }
  have huv : u = v := H.basis.ext fun j => by
    change E ((H.basis j).toLinearMap x) = (H.basis j).toLinearMap (E x)
    rw [H.basis_word]
    exact hw (H.words j) x
  exact congrArg (fun b : IntertwiningMap R R →ₗ[ℂ] CP => b a) huv
end Support

section OriginalFixedPoints
variable {A V I BIdx : Type*} [Group A]
  (F sigma gamma : A →* A) (f : ℕ)
  (hF : ∀ x, F x = gamma (sigma^[f] x))
  (hcomm : Function.Commute F sigma) (hbij : Function.Bijective sigma)
  (lift : W → A) (hprime : ∀ w, sigma (lift w) = lift w)
  (hgraph : ∀ w, gamma (lift w) = lift (D.graphW w))
  [Fintype (SkewFixedPoints.fixedSubgroup F)]
  [AddCommGroup V] [Module ℂ V]

local notation "S" => SkewFixedPoints.fixedSubgroup F
local notation "phi" => CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij

variable (P : Subgroup S) (rho : Representation ℂ P V)
  (relativeCoset : I → Q) (hfixed : ∀ i, D.graphQ (relativeCoset i) = relativeCoset i)

local notation "n" => fun i => representative D F sigma gamma f hF lift hprime hgraph
  (relativeCoset i) (hfixed i)

/-- The original fixed-point carrier and SAME pinned support representatives
give centrality; field-fixed support is a conclusion, not an input. -/
theorem fixed_point_commutes
    (H : SupportPresentation (BIdx := BIdx) P rho (n))
    (hP : P.map (phi).toMonoidHom = P) (T : V ≃ₗ[ℂ] V)
    (hT : ∀ (p : P) (v : V), T (rho p v) =
      rho (subgroupEquiv (phi) P P hP p) (T v))
    (a : IntertwiningMap (Representation.coind P.subtype rho)
      (Representation.coind P.subtype rho)) :
    Commute (CoinducedAutomorphismSupportR24.transportUnit (phi) P hP rho T hT).val
      a.toLinearMap := by
  apply LinearMap.ext
  intro x
  exact commutes P rho (n) H (phi) hP T hT
    (fun i => representative_fixed D F sigma gamma f hF lift hprime hgraph
      hcomm hbij (relativeCoset i) (hfixed i)) a x
end OriginalFixedPoints

end Feit.TwistedHarishChandraCommutantR28
