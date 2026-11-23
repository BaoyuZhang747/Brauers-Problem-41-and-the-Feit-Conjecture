import Feit.ParabolicLeviProjectionR13
import Feit.CoinducedAutomorphismTransportR13

/-! Covariance of the original coefficient representation passes through the
actual Levi projection. The parabolic covariance needed by coinduction is
derived, rather than supplied as a separate equation. -/
noncomputable section
namespace Feit.ParabolicInflationCovarianceR13
open ParabolicLeviProjectionR13

section Naturality
variable {G G' k V V' : Type*} [Group G] [Group G'] [Semiring k]
  [AddCommMonoid V] [Module k V] [AddCommMonoid V'] [Module k V']
  (P L U : Subgroup G) (hLP : L ≤ P) (hUP : U ≤ P)
  (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = l * u)
  [(U.subgroupOf P).Normal]
  (P' L' U' : Subgroup G') (hL'P' : L' ≤ P') (hU'P' : U' ≤ P')
  (hdis' : L' ⊓ U' = ⊥)
  (hfactor' : ∀ p : P', ∃ l : L', ∃ u : U', (p : G') = l * u)
  [(U'.subgroupOf P').Normal]

theorem inflate_covariance (f : G →* G')
    (hP : ∀ x ∈ P, f x ∈ P') (hL : ∀ x ∈ L, f x ∈ L')
    (hU : ∀ x ∈ U, f x ∈ U')
    (ρ : Representation k L V) (ρ' : Representation k L' V') (q : V →ₗ[k] V')
    (hq : ∀ (l : L) (v : V), q (ρ l v) = ρ' (restrictMap f L L' hL l) (q v))
    (p : P) (v : V) :
    q (inflate P L U hLP hUP hdis hfactor ρ p v) =
      inflate P' L' U' hL'P' hU'P' hdis' hfactor' ρ'
        (restrictMap f P P' hP p) (q v) := by
  change q (ρ (projection P L U hLP hUP hdis hfactor p) v) =
    ρ' (projection P' L' U' hL'P' hU'P' hdis' hfactor'
      (restrictMap f P P' hP p)) (q v)
  rw [projection_natural P L U hLP hUP hdis hfactor
    P' L' U' hL'P' hU'P' hdis' hfactor' f hP hL hU p]
  exact hq _ v

end Naturality
section Automorphism
variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
  (P L U P' L' U' : Subgroup G)
  (hLP : L ≤ P) (hUP : U ≤ P) (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = l * u)
  [(U.subgroupOf P).Normal]
  (hL'P' : L' ≤ P') (hU'P' : U' ≤ P') (hdis' : L' ⊓ U' = ⊥)
  (hfactor' : ∀ p : P', ∃ l : L', ∃ u : U', (p : G) = l * u)
  [(U'.subgroupOf P').Normal]

theorem inflate_automorphism_covariance (a : MulAut G)
    (hP : P.map a.toMonoidHom = P')
    (hL : ∀ x ∈ L, a x ∈ L') (hU : ∀ x ∈ U, a x ∈ U')
    (ρ : Representation ℂ L V) (ρ' : Representation ℂ L' V) (q : Module.End ℂ V)
    (hq : ∀ (l : L) (v : V), q (ρ l v) =
      ρ' (restrictMap a.toMonoidHom L L' hL l) (q v)) (p : P) (v : V) :
    q (inflate P L U hLP hUP hdis hfactor ρ p v) =
      inflate P' L' U' hL'P' hU'P' hdis' hfactor' ρ'
        (CoinducedAutomorphismTransportR13.subgroupEquiv a P P' hP p) (q v) := by
  have hp : ∀ x ∈ P, a x ∈ P' := by
    intro x hx
    rw [← hP]
    exact ⟨x, hx, rfl⟩
  have he : restrictMap a.toMonoidHom P P' hp p =
      CoinducedAutomorphismTransportR13.subgroupEquiv a P P' hP p := Subtype.ext rfl
  rw [← he]
  exact inflate_covariance P L U hLP hUP hdis hfactor
    P' L' U' hL'P' hU'P' hdis' hfactor' a.toMonoidHom hp hL hU ρ ρ' q hq p v

end Automorphism
end Feit.ParabolicInflationCovarianceR13
