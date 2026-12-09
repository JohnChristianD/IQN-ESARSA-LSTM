{-# OPTIONS --without-K --guardedness #-}

module CantorContinuity where

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma

record Cantor : Set where
  coinductive
  constructor _∷ᶜ_
  field
    bit  : Bool
    tail : Cantor

open Cantor public

data Agreement : Nat → Cantor → Cantor → Set where
  agree-zero : ∀ {α β} → Agreement zero α β
  agree-suc :
    ∀ {n α β} →
    Agreement n (tail α) (tail β) →
    bit α ≡ bit β →
    Agreement (suc n) α β

data InductiveContinuity (f : Cantor → Nat) : Set where
  constant :
    (n : Nat) →
    ((α β : Cantor) → Agreement n α β → f α ≡ f β) →
    InductiveContinuity f
  branch :
    InductiveContinuity (λ α → f (false ∷ᶜ α)) →
    InductiveContinuity (λ α → f (true ∷ᶜ α)) →
    InductiveContinuity f

cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cantorEta : (α : Cantor) → α ≡ (bit α ∷ᶜ tail α)
cantorEta α = refl

agreePrefix :
  ∀ {n m α β} →
  Agreement (n + m) α β →
  Agreement n α β
agreePrefix {zero} p = agree-zero
agreePrefix {suc n} (agree-suc p e) =
  agree-suc (agreePrefix p) e

cantorModulus :
  ∀ {f : Cantor → Nat} →
  InductiveContinuity f →
  Σ Nat (λ n → (α β : Cantor) → Agreement n α β → f α ≡ f β)
cantorModulus (constant n proof) = n , proof
cantorModulus (branch left right) with cantorModulus left | cantorModulus right
... | n₀ , proof₀ | n₁ , proof₁ =
  suc (n₀ + n₁) , agreement
  where
    agreement :
      (α β : Cantor) →
      Agreement (suc (n₀ + n₁)) α β →
      _ ≡ _
    agreement α β (agree-suc rest head-eq)
      with bit α | bit β | head-eq
    ... | false | false | refl =
      trans (cong f (cantorEta α))
        (trans
          (proof₀ (tail α) (tail β) (agreePrefix rest))
          (sym (cong f (cantorEta β))))
    ... | true | true | refl =
      trans (cong f (cantorEta α))
        (trans
          (proof₁ (tail α) (tail β) (agreePrefix rest))
          (sym (cong f (cantorEta β))))
    ... | false | true | ()
    ... | true | false | ()

cantorSigmaContinuity :
  (f : Cantor → Nat) →
  InductiveContinuity f →
  Σ Nat (λ n → (α β : Cantor) → Agreement n α β → f α ≡ f β)
cantorSigmaContinuity f = cantorModulus
