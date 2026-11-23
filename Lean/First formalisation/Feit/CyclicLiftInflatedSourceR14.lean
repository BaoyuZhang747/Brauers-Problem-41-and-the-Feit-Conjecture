import Feit.CyclicLiftSourceTransportR14
import Feit.ParabolicInflationCovarianceR13

/-! The chosen original extension derives Levi covariance. The actual Levi
projection then gives transport into the original inflated target carrier. -/
noncomputable section
namespace Feit.CyclicLiftInflatedSourceR14
open CyclicAutomorphismAmbient (Ambient normal normalEquiv)
open CyclicLiftGeometryR14 (lift)
open CyclicLiftQuotientR14 (carrier generator)
open CyclicLiftSourceTransportR14 (action action_lift lowerHom sourceUnit)
open CoinducedAutomorphismTransportR13 (subgroupEquiv)
open ParabolicLeviProjectionR13 (inflate restrictMap)

variable {K S V : Type*} [Field K] [Group S] [Fintype S]
  [AddCommGroup V] [Module K V]
  (phi : MulAut S) (L : Subgroup S) (n : S)
  (hL : L.map phi.toMonoidHom = L)
  (hn : n ∈ Subgroup.normalizer (L : Set S))

include hL hn in
theorem action_lower : L.map (action phi (lift phi n)).toMonoidHom = L := by
  rw [action_lift]
  change L.map ((MulAut.conj n).toMonoidHom.comp phi.toMonoidHom) = L
  rw [← Subgroup.map_map, hL]
  exact Subgroup.mem_normalizer_iff_map_conj_eq.mp hn

def lowerAction : L ≃* L :=
  subgroupEquiv (action phi (lift phi n)) L L (action_lower phi L n hL hn)

theorem lowerHom_conjugate (l : L) :
    generator phi L n * lowerHom phi L n l * (generator phi L n)⁻¹ =
      lowerHom phi L n (lowerAction phi L n hL hn l) := by
  apply Subtype.ext
  change lift phi n * SemidirectProduct.inl (l : S) * (lift phi n)⁻¹ =
    SemidirectProduct.inl (action phi (lift phi n) (l : S))
  have he := congrArg (fun x : normal phi => (x : Ambient phi))
    ((normalEquiv phi).apply_symm_apply
      (conjugationAction (normal phi) (lift phi n) (normalEquiv phi (l : S))))
  exact he.symm

variable (Ξ : Representation K (carrier phi L n) V) (ρ : Representation K L V)
  (hext : ∀ l : L, Ξ (lowerHom phi L n l) = ρ l)

include hext in
theorem source_lower_covariance (l : L) :
    (sourceUnit phi L n Ξ).val * ρ l =
      ρ (lowerAction phi L n hL hn l) * (sourceUnit phi L n Ξ).val := by
  have hg := mul_inv_eq_iff_eq_mul.mp (lowerHom_conjugate phi L n hL hn l)
  simpa only [map_mul, hext, CyclicLiftSourceTransportR14.sourceUnit_val] using
    congrArg Ξ hg

variable (P U Q W : Subgroup S)
  (hLP : L ≤ P) (hUP : U ≤ P) (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : S) = l * u)
  [(U.subgroupOf P).Normal]
  (hLQ : L ≤ Q) (hWQ : W ≤ Q) (hdis' : L ⊓ W = ⊥)
  (hfactor' : ∀ q : Q, ∃ l : L, ∃ w : W, (q : S) = l * w)
  [(W.subgroupOf Q).Normal]
  (hPQ : P.map (action phi (lift phi n)).toMonoidHom = Q)
  (hUW : ∀ x ∈ U, action phi (lift phi n) x ∈ W)

include hL hn hext hUW in
theorem source_inflate_covariance (p : P) (v : V) :
    (sourceUnit phi L n Ξ).val (inflate P L U hLP hUP hdis hfactor ρ p v) =
      inflate Q L W hLQ hWQ hdis' hfactor' ρ
        (subgroupEquiv (action phi (lift phi n)) P Q hPQ p)
        ((sourceUnit phi L n Ξ).val v) := by
  have hp : ∀ x ∈ P, action phi (lift phi n) x ∈ Q := by
    intro x hx
    rw [← hPQ]
    exact ⟨x, hx, rfl⟩
  have hl : ∀ x ∈ L, action phi (lift phi n) x ∈ L :=
    fun x hx => (lowerAction phi L n hL hn ⟨x, hx⟩).property
  have he : restrictMap (action phi (lift phi n)).toMonoidHom P Q hp p =
      subgroupEquiv (action phi (lift phi n)) P Q hPQ p := Subtype.ext rfl
  rw [← he]
  apply ParabolicInflationCovarianceR13.inflate_covariance
    P L U hLP hUP hdis hfactor Q L W hLQ hWQ hdis' hfactor'
    (action phi (lift phi n)).toMonoidHom hp hl hUW ρ ρ (sourceUnit phi L n Ξ).val
  intro l v
  have heL : restrictMap (action phi (lift phi n)).toMonoidHom L L hl l =
      lowerAction phi L n hL hn l := Subtype.ext rfl
  rw [heL]
  exact LinearMap.congr_fun (source_lower_covariance phi L n hL hn Ξ ρ hext l) v

def coinducedEquiv :
    Representation.Equiv (Representation.coind P.subtype
      (inflate P L U hLP hUP hdis hfactor ρ))
      ((Representation.coind Q.subtype (inflate Q L W hLQ hWQ hdis' hfactor' ρ)).comp
        (action phi (lift phi n)).toMonoidHom) :=
  CoinducedCoefficientTransportR13.equiv (action phi (lift phi n)) P Q hPQ
    (inflate P L U hLP hUP hdis hfactor ρ) (inflate Q L W hLQ hWQ hdis' hfactor' ρ)
    (LinearMap.GeneralLinearGroup.toLinearEquiv (sourceUnit phi L n Ξ))
    (source_inflate_covariance phi L n hL hn Ξ ρ hext
      P U Q W hLP hUP hdis hfactor hLQ hWQ hdis' hfactor' hPQ hUW)

theorem coinducedEquiv_apply
    (f : Representation.coindV P.subtype (inflate P L U hLP hUP hdis hfactor ρ)) :
    (coinducedEquiv phi L n hL hn Ξ ρ hext
      P U Q W hLP hUP hdis hfactor hLQ hWQ hdis' hfactor' hPQ hUW f).val =
      CyclicLiftSourceTransportR14.raw phi L n Ξ f.val := rfl

theorem coinducedEquiv_right (g : S)
    (f : Representation.coindV P.subtype (inflate P L U hLP hUP hdis hfactor ρ)) :
    coinducedEquiv phi L n hL hn Ξ ρ hext
      P U Q W hLP hUP hdis hfactor hLQ hWQ hdis' hfactor' hPQ hUW
      (Representation.coind P.subtype (inflate P L U hLP hUP hdis hfactor ρ) g f) =
    Representation.coind Q.subtype (inflate Q L W hLQ hWQ hdis' hfactor' ρ)
      (action phi (lift phi n) g)
      (coinducedEquiv phi L n hL hn Ξ ρ hext
        P U Q W hLP hUP hdis hfactor hLQ hWQ hdis' hfactor' hPQ hUW f) :=
  CoinducedCoefficientTransportR13.map_right (action phi (lift phi n)) P Q hPQ
    (inflate P L U hLP hUP hdis hfactor ρ) (inflate Q L W hLQ hWQ hdis' hfactor' ρ)
    (sourceUnit phi L n Ξ).val
    (source_inflate_covariance phi L n hL hn Ξ ρ hext
      P U Q W hLP hUP hdis hfactor hLQ hWQ hdis' hfactor' hPQ hUW) g f

end Feit.CyclicLiftInflatedSourceR14
