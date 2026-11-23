import Feit.CyclicLiftLeviProjectionR25
import Feit.CyclicComplexCharacterReturnR20

/-! Inflate the prescribed Levi cyclic extension to the actual parabolic
cyclic carrier. All declarations use native explicit binders. The same
generator operator, response and quotient line are retained. -/
noncomputable section
namespace Feit.CyclicLiftLeviInflationExplicitR25
open CyclicAutomorphismAmbient (Ambient normal)
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier generator transportedLine transportedLine_mk)
open CyclicLiftSourceTransportR14 (lowerHom sourceUnit)
open CyclicLiftLeviProjectionR25

def inflation {S K V : Type*} [Group S] [Fintype S] [Field K]
    [AddCommGroup V] [Module K V] (phi : MulAut S) (P L U : Subgroup S) (hLP : L ≤ P) (hUP : U ≤ P)
    (hdis : L ⊓ U = ⊥)
    (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : S) = l * u)
    [(U.subgroupOf P).Normal]
    (hP : P.map phi.toMonoidHom = P) (hL : L.map phi.toMonoidHom = L)
    (hU : U.map phi.toMonoidHom = U)
    (Xi : Representation K (carrier phi L 1) V) :
    Representation K (carrier phi P 1) V :=
  Xi.comp (cyclicProjection phi P L U hLP hUP hdis hfactor hP hL hU)

theorem inflation_generator
    {S K V : Type*} [Group S] [Fintype S] [Field K]
    [AddCommGroup V] [Module K V]
    (phi : MulAut S) (P L U : Subgroup S) (hLP : L ≤ P) (hUP : U ≤ P)
    (hdis : L ⊓ U = ⊥)
    (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : S) = l * u)
    [(U.subgroupOf P).Normal]
    (hP : P.map phi.toMonoidHom = P) (hL : L.map phi.toMonoidHom = L)
    (hU : U.map phi.toMonoidHom = U)
    (Xi : Representation K (carrier phi L 1) V) :
    inflation phi P L U hLP hUP hdis hfactor hP hL hU Xi (generator phi P 1) =
      Xi (generator phi L 1) := by
  change Xi ((cyclicProjection phi P L U hLP hUP hdis hfactor hP hL hU) (generator phi P 1)) = _
  rw [projection_generator]

theorem inflation_sourceUnit
    {S K V : Type*} [Group S] [Fintype S] [Field K]
    [AddCommGroup V] [Module K V]
    (phi : MulAut S) (P L U : Subgroup S) (hLP : L ≤ P) (hUP : U ≤ P)
    (hdis : L ⊓ U = ⊥)
    (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : S) = l * u)
    [(U.subgroupOf P).Normal]
    (hP : P.map phi.toMonoidHom = P) (hL : L.map phi.toMonoidHom = L)
    (hU : U.map phi.toMonoidHom = U)
    (Xi : Representation K (carrier phi L 1) V) :
    sourceUnit phi P 1 (inflation phi P L U hLP hUP hdis hfactor hP hL hU Xi) =
      sourceUnit phi L 1 Xi := by
  apply Units.ext
  exact inflation_generator phi P L U hLP hUP hdis hfactor hP hL hU Xi

theorem inflation_restriction
    {S K V : Type*} [Group S] [Fintype S] [Field K]
    [AddCommGroup V] [Module K V]
    (phi : MulAut S) (P L U : Subgroup S) (hLP : L ≤ P) (hUP : U ≤ P)
    (hdis : L ⊓ U = ⊥)
    (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : S) = l * u)
    [(U.subgroupOf P).Normal]
    (hP : P.map phi.toMonoidHom = P) (hL : L.map phi.toMonoidHom = L)
    (hU : U.map phi.toMonoidHom = U)
    (Xi : Representation K (carrier phi L 1) V) :
    (inflation phi P L U hLP hUP hdis hfactor hP hL hU Xi).comp
      (inclusion phi P L hLP) = Xi := by
  apply MonoidHom.ext
  intro x
  change Xi ((cyclicProjection phi P L U hLP hUP hdis hfactor hP hL hU) (inclusion phi P L hLP x)) = Xi x
  rw [projection_inclusion]

theorem inflation_irreducible_iff
    {S K V : Type*} [Group S] [Fintype S] [Field K]
    [AddCommGroup V] [Module K V]
    (phi : MulAut S) (P L U : Subgroup S) (hLP : L ≤ P) (hUP : U ≤ P)
    (hdis : L ⊓ U = ⊥)
    (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : S) = l * u)
    [(U.subgroupOf P).Normal]
    (hP : P.map phi.toMonoidHom = P) (hL : L.map phi.toMonoidHom = L)
    (hU : U.map phi.toMonoidHom = U)
    (Xi : Representation K (carrier phi L 1) V) :
    Representation.IsIrreducible
      (inflation phi P L U hLP hUP hdis hfactor hP hL hU Xi) ↔
      Representation.IsIrreducible Xi :=
  Feit.isIrreducible_comp_iff_of_surjective Xi (cyclicProjection phi P L U hLP hUP hdis hfactor hP hL hU)
    (projection_surjective phi P L U hLP hUP hdis hfactor hP hL hU)

theorem inflation_lowerHom
    {S K V : Type*} [Group S] [Fintype S] [Field K]
    [AddCommGroup V] [Module K V]
    (phi : MulAut S) (P L U : Subgroup S) (hLP : L ≤ P) (hUP : U ≤ P)
    (hdis : L ⊓ U = ⊥)
    (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : S) = l * u)
    [(U.subgroupOf P).Normal]
    (hP : P.map phi.toMonoidHom = P) (hL : L.map phi.toMonoidHom = L)
    (hU : U.map phi.toMonoidHom = U)
    (Xi : Representation K (carrier phi L 1) V) (rho : Representation K L V)
    (hext : ∀ l : L, Xi (lowerHom phi L 1 l) = rho l) (p : P) :
    inflation phi P L U hLP hUP hdis hfactor hP hL hU Xi (lowerHom phi P 1 p) =
      ParabolicLeviProjectionR13.inflate P L U hLP hUP hdis hfactor rho p := by
  change Xi ((cyclicProjection phi P L U hLP hUP hdis hfactor hP hL hU) (lowerHom phi P 1 p)) =
    rho (ParabolicLeviProjectionR13.projection P L U hLP hUP hdis hfactor p)
  rw [projection_lowerHom, hext]

theorem quotient_line
    {S K : Type*} [Group S] [Fintype S] [Field K]
    (phi : MulAut S) (P L U : Subgroup S) (hLP : L ≤ P) (hUP : U ≤ P)
    (hdis : L ⊓ U = ⊥)
    (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : S) = l * u)
    [(U.subgroupOf P).Normal]
    (hP : P.map phi.toMonoidHom = P) (hL : L.map phi.toMonoidHom = L)
    (hU : U.map phi.toMonoidHom = U)
    (nu : letI := normalL phi L hL
      carrier phi L 1 ⧸ (lower phi L).subgroupOf (carrier phi L 1) →* Kˣ) (g : (carrier phi P 1)) :
    letI := normalL phi L hL
    transportedLine (Z := Kˣ) phi L 1 hL (Subgroup.one_mem _) (orderOf phi) rfl
      (map_one phi) (by simpa only [one_pow] using L.one_mem) nu
      (QuotientGroup.mk' (normal phi) (g : Ambient phi)) =
        nu (QuotientGroup.mk' ((lower phi L).subgroupOf (carrier phi L 1)) ((cyclicProjection phi P L U hLP hUP hdis hfactor hP hL hU) g)) := by
  letI := normalL phi L hL
  have h := transportedLine_mk (Z := Kˣ) phi L 1 hL (Subgroup.one_mem _) (orderOf phi) rfl
    (map_one phi) (by simpa only [one_pow] using L.one_mem) nu ((cyclicProjection phi P L U hLP hUP hdis hfactor hP hL hU) g)
  rw [projection_ambient_quotient] at h
  exact h

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

theorem inflation_return
    {S K V : Type*} [Group S] [Fintype S] [Field K]
    [AddCommGroup V] [Module K V]
    (phi : MulAut S) (P L U : Subgroup S) (hLP : L ≤ P) (hUP : U ≤ P)
    (hdis : L ⊓ U = ⊥)
    (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : S) = l * u)
    [(U.subgroupOf P).Normal]
    (hP : P.map phi.toMonoidHom = P) (hL : L.map phi.toMonoidHom = L)
    (hU : U.map phi.toMonoidHom = U)
    (Xi : Representation K (carrier phi L 1) V)
    (nu : letI := normalL phi L hL
      carrier phi L 1 ⧸ (lower phi L).subgroupOf (carrier phi L 1) →* Kˣ)
    (gamma : K ≃+* K) (A : V ≃ₛₗ[RingHomClass.toRingHom gamma] V)
    (hreturn : letI := normalL phi L hL
      ∀ (g : carrier phi L 1) (x : V), A (Xi g x) =
        (nu (QuotientGroup.mk' ((lower phi L).subgroupOf (carrier phi L 1)) g) : K) •
          Xi g (A x)) (g : (carrier phi P 1)) (x : V) :
    A (inflation phi P L U hLP hUP hdis hfactor hP hL hU Xi g x) =
      (transportedLine (Z := Kˣ) phi L 1 hL (Subgroup.one_mem _) (orderOf phi) rfl
        (map_one phi) (by simpa only [one_pow] using L.one_mem) nu
        (QuotientGroup.mk' (normal phi) (g : Ambient phi)) : K) •
      inflation phi P L U hLP hUP hdis hfactor hP hL hU Xi g (A x) := by
  letI := normalL phi L hL
  rw [quotient_line phi P L U hLP hUP hdis hfactor hP hL hU nu g]
  exact hreturn ((cyclicProjection phi P L U hLP hUP hdis hfactor hP hL hU) g) x

theorem inflation_character_return
    {S K V : Type*} [Group S] [Fintype S] [Field K]
    [AddCommGroup V] [Module K V]
    (phi : MulAut S) (P L U : Subgroup S) (hLP : L ≤ P) (hUP : U ≤ P)
    (hdis : L ⊓ U = ⊥)
    (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : S) = l * u)
    [(U.subgroupOf P).Normal]
    (hP : P.map phi.toMonoidHom = P) (hL : L.map phi.toMonoidHom = L)
    (hU : U.map phi.toMonoidHom = U)
    (Xi : Representation K (carrier phi L 1) V)
    (nu : letI := normalL phi L hL
      carrier phi L 1 ⧸ (lower phi L).subgroupOf (carrier phi L 1) →* Kˣ)
    (gamma : K ≃+* K) (A : V ≃ₛₗ[RingHomClass.toRingHom gamma] V)
    (hreturn : letI := normalL phi L hL
      ∀ (g : carrier phi L 1) (x : V), A (Xi g x) =
        (nu (QuotientGroup.mk' ((lower phi L).subgroupOf (carrier phi L 1)) g) : K) •
          Xi g (A x)) [FiniteDimensional K V] (g : (carrier phi P 1)) :
    gamma ((inflation phi P L U hLP hUP hdis hfactor hP hL hU Xi).character g) =
      (transportedLine (Z := Kˣ) phi L 1 hL (Subgroup.one_mem _) (orderOf phi) rfl
        (map_one phi) (by simpa only [one_pow] using L.one_mem) nu
        (QuotientGroup.mk' (normal phi) (g : Ambient phi)) : K) *
      (inflation phi P L U hLP hUP hdis hfactor hP hL hU Xi).character g :=
  CyclicComplexCharacterReturnR20.character_return
    (inflation phi P L U hLP hUP hdis hfactor hP hL hU Xi) gamma A _
    (inflation_return phi P L U hLP hUP hdis hfactor hP hL hU Xi nu gamma A hreturn) g

end Feit.CyclicLiftLeviInflationExplicitR25
