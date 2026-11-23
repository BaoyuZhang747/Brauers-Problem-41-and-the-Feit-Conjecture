import Feit.FiniteSourceTwoColourTorusR6
import Feit.MatrixPrimarySupportR3

/-! Weighted values of the literal two-colour scalar-orbit label. The small
coset is contained in the large one: its contribution is subtracted from the
second colour by a proved pointwise balance, rather than by an assumed
disjoint-support model. The resulting formula applies to arbitrary natural
values on Young diagrams vanishing at the empty diagram. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.FiniteTwoColourWeightedValuesR6
open Function BoundedPermutationOrbitsR3 BoundedOrbitFixedPointSumR3
open FiniteTorusCharacterFourierR3 OrdinaryUniformRootCosetR6
open FiniteSourceTwoColourTorusR6 StaircaseYoungDiagramsR2

variable {L : Type*} [Field L]

theorem scalarColour_value_balance (k : ℕ) (lam : Lˣ) (a b : ℕ)
    (g : YoungDiagram → ℕ) (hg : g ⊥=0) (x : Lˣ) :
    g (scalarColour k lam a b x) + (if x∈coset k lam then g (staircase b) else 0) =
      (if x∈coset k lam then g (staircase a) else 0) +
        (if x∈coset (2*k) lam then g (staircase b) else 0) := by
  by_cases hx : x∈coset k lam
  · simp only [scalarColour,if_pos hx,if_pos (small_subset_large k lam hx)]
  · by_cases hy : x∈coset (2*k) lam <;> simp [scalarColour,hx,hy,hg]

variable (φ : MulAut Lˣ) (k : ℕ) [NeZero k] (lam : Lˣ)
  (hstable : Stable φ k lam)
  (F : Type*) [Field F] [Finite F] [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) (ψ : SourceFiniteFieldConventionR5.Convention L p)

include hstable F p ψ in
theorem indicator_sum (N : ℕ) [Finite (fixedTorus φ N.factorial)]
    (hkp : k.Coprime p) (hkN : k≤N) (v : ℕ) :
    letI : Fintype (fixedTorus φ N.factorial) := Fintype.ofFinite _
    (∑x : fixedTorus φ N.factorial,if x.val∈coset k lam then v else 0)=k*v := by
  letI : Fintype (fixedTorus φ N.factorial) := Fintype.ofFinite _
  letI : Fintype (coset k lam) := Fintype.ofFinite _
  let e := toTorus φ k lam hstable F p ψ hkp N hkN
  have he := Fintype.sum_of_injective e
    (toTorus_injective φ k lam hstable F p ψ hkp N hkN)
    (fun _ : coset k lam => v)
    (fun x => if x.val∈coset k lam then v else 0)
    (by
      intro x hx
      have hm : x.val∉coset k lam := by
        intro hm
        exact hx ⟨⟨x.val,hm⟩,Subtype.ext rfl⟩
      exact if_neg hm)
    (by
      intro x
      change v=if x.val∈coset k lam then v else 0
      rw [if_pos x.property])
  rw [← he]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card,coset_card F p ψ k hkp lam]
  rfl

variable (h2kp : (2*k).Coprime p) (a b : ℕ) (ha : 0<a) (hb : 0<b)
  [Finite (fixedTorus φ (rank k a b).factorial)]
local instance torusFintype : Fintype (fixedTorus φ (rank k a b).factorial) :=
  Fintype.ofFinite _
local instance orbitFintype : Fintype
    (Orbits (torusAutomorphism φ (rank k a b).factorial).toEquiv) := Fintype.ofFinite _
local instance boundedFinite : Finite
    (BoundedOrbits (torusAutomorphism φ (rank k a b).factorial).toEquiv (rank k a b)) :=
  Finite.of_injective Subtype.val Subtype.val_injective
local instance boundedFintype : Fintype
    (BoundedOrbits (torusAutomorphism φ (rank k a b).factorial).toEquiv (rank k a b)) :=
  Fintype.ofFinite _

include hstable F p ψ h2kp ha hb in
theorem point_value_sum (g : YoungDiagram → ℕ) (hg : g ⊥=0) :
    (∑x : fixedTorus φ (rank k a b).factorial,g (scalarColour k lam a b x.val)) =
      k*g (staircase a)+k*g (staircase b) := by
  have hsmall : k≤rank k a b := (by omega : k≤2*k).trans (two_k_le_rank k ha hb)
  have hs := congrArg
    (fun f : fixedTorus φ (rank k a b).factorial → ℕ => ∑x,f x)
    (funext fun x : fixedTorus φ (rank k a b).factorial =>
      scalarColour_value_balance k lam a b g hg x.val)
  simp only [Finset.sum_add_distrib] at hs
  rw [indicator_sum φ k lam hstable F p ψ (rank k a b)
      (small_coprime k p h2kp) hsmall,
    indicator_sum φ k lam hstable F p ψ (rank k a b)
      (small_coprime k p h2kp) hsmall,
    indicator_sum φ (2*k) lam (largeStable φ k lam hstable) F p ψ
      (rank k a b) h2kp (two_k_le_rank k ha hb)] at hs
  have hf : k*g (staircase a)+2*k*g (staircase b)=
      (k*g (staircase a)+k*g (staircase b))+k*g (staircase b) := by ring
  exact Nat.add_right_cancel (hs.trans hf)

include F p ψ h2kp ha hb in
theorem orbit_value_sum (g : YoungDiagram → ℕ) (hg : g ⊥=0) :
    (∑o : Orbits (torusAutomorphism φ (rank k a b).factorial).toEquiv,
      orbitDegree (torusAutomorphism φ (rank k a b).factorial).toEquiv o *
        g (orbitLabel φ k lam hstable a b (rank k a b).factorial o)) =
      k*g (staircase a)+k*g (staircase b) := by
  calc
    _ = ∑o : Orbits (torusAutomorphism φ (rank k a b).factorial).toEquiv,
        ∑x : {x : fixedTorus φ (rank k a b).factorial // Quotient.mk _ x=o},
          g (scalarColour k lam a b x.val.val) := by
      apply Finset.sum_congr rfl
      intro o _
      rw [← orbit_fiber_card (torusAutomorphism φ (rank k a b).factorial).toEquiv o]
      have he (x : {x : fixedTorus φ (rank k a b).factorial // Quotient.mk _ x=o}) :
          scalarColour k lam a b x.val.val =
            orbitLabel φ k lam hstable a b (rank k a b).factorial o :=
        (orbitLabel_mk φ k lam hstable a b _ ha x.val).symm.trans
          (congrArg (orbitLabel φ k lam hstable a b (rank k a b).factorial) x.property)
      simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        Nat.card_eq_fintype_card,Nat.cast_id]
    _ = ∑x : fixedTorus φ (rank k a b).factorial,g (scalarColour k lam a b x.val) :=
      Fintype.sum_fiberwise
        (fun x : fixedTorus φ (rank k a b).factorial =>
          (Quotient.mk _ x : Orbits (torusAutomorphism φ (rank k a b).factorial).toEquiv))
        (fun x => g (scalarColour k lam a b x.val))
    _ = _ := point_value_sum φ k lam hstable F p ψ h2kp a b ha hb g hg

include F p ψ h2kp ha hb in
theorem bounded_value_sum (g : YoungDiagram → ℕ) (hg : g ⊥=0) :
    (∑o : BoundedOrbits (torusAutomorphism φ (rank k a b).factorial).toEquiv (rank k a b),
      degree (torusAutomorphism φ (rank k a b).factorial).toEquiv o *
        g ((labels φ k lam hstable F p ψ h2kp a b ha hb).val o)) =
      k*g (staircase a)+k*g (staircase b) := by
  let emb : BoundedOrbits (torusAutomorphism φ (rank k a b).factorial).toEquiv (rank k a b) ↪
      Orbits (torusAutomorphism φ (rank k a b).factorial).toEquiv :=
    ⟨Subtype.val,Subtype.val_injective⟩
  calc
    _ = ∑o : Orbits (torusAutomorphism φ (rank k a b).factorial).toEquiv,
        orbitDegree (torusAutomorphism φ (rank k a b).factorial).toEquiv o *
          g (orbitLabel φ k lam hstable a b (rank k a b).factorial o) := by
      apply Fintype.sum_of_injective emb emb.injective
      · intro o ho
        have hz : (orbitLabel φ k lam hstable a b (rank k a b).factorial o).card=0 := by
          by_contra hn
          exact ho ⟨⟨o,supported_degree_bounds φ k lam hstable F p ψ h2kp a b ha hb o hn⟩,rfl⟩
        rw [(MatrixPrimarySupportR3.diagram_card_eq_zero _).mp hz,hg,mul_zero]
      · intro o
        rfl
    _ = _ := orbit_value_sum φ k lam hstable F p ψ h2kp a b ha hb g hg

theorem label_eq_one_of_two
    (o : BoundedOrbits (torusAutomorphism φ (rank k a b).factorial).toEquiv (rank k a b))
    (ho : (labels φ k lam hstable F p ψ h2kp a b ha hb).val o≠⊥) :
    (labels φ k lam hstable F p ψ h2kp a b ha hb).val o=staircase a ∨
      (labels φ k lam hstable F p ψ h2kp a b ha hb).val o=staircase b := by
  rw [labels_apply φ k lam hstable F p ψ h2kp a b ha hb o o.val.out
    (Quotient.out_eq o.val)] at ho ⊢
  unfold scalarColour at ho ⊢
  split_ifs <;> simp_all

end Feit.FiniteTwoColourWeightedValuesR6
