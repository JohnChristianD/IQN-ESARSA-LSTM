{-# OPTIONS --safe --without-K --exact-split #-}

module FullCoupled.InductiveFanTheorem where

-- A proof-relevant, binary inductive bar.  The three constructors are the
-- base, extension (rho), and binary fan (F) inferences.
--
-- This file is deliberately standalone: no postulates, extensionality,
-- quotient machinery, reflection, or unsafe termination options.

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)

data Bit : Set where
  bit0 bit1 : Bit

Stream : Set
Stream = Nat → Bit

snoc : ∀ {A : Set} → List A → A → List A
snoc [] x = x ∷ []
snoc (y ∷ ys) x = y ∷ snoc ys x

tailStream : Stream → Stream
tailStream α n = α (suc n)

prependStream : Bit → Stream → Stream
prependStream b α zero = b
prependStream b α (suc n) = α n

-- Prefix extension is structurally recursive on its length.
prefixFrom : List Bit → Stream → Nat → List Bit
prefixFrom xs α zero = xs
prefixFrom xs α (suc n) =
  prefixFrom (snoc xs (α zero)) (tailStream α) n

Monotone : (List Bit → Set) → Set
Monotone U = ∀ xs b → U xs → U (snoc xs b)

data InductiveBar (U : List Bit → Set) : List Bit → Set where
  bar-base :
    ∀ {xs} → U xs → InductiveBar U xs

  bar-extend :
    ∀ {xs b} → InductiveBar U xs → InductiveBar U (snoc xs b)

  bar-fork :
    ∀ {xs} →
    InductiveBar U (snoc xs bit0) →
    InductiveBar U (snoc xs bit1) →
    InductiveBar U xs

infix 4 _<_

data _<_ : Nat → Nat → Set where
  z<s : ∀ {n} → zero < suc n
  s<s : ∀ {m n} → m < n → suc m < suc n

maxNat : Nat → Nat → Nat
maxNat zero n = n
maxNat (suc m) zero = suc m
maxNat (suc m) (suc n) = suc (maxNat m n)

weakenRight : ∀ {m n} → m < n → m < suc n
weakenRight z<s = z<s
weakenRight (s<s p) = s<s (weakenRight p)

belowMaxLeft : ∀ {k m n} → k < m → k < maxNat m n
belowMaxLeft {m = zero} ()
belowMaxLeft {m = suc m} {n = zero} p = p
belowMaxLeft {m = suc m} {n = suc n} z<s = z<s
belowMaxLeft {m = suc m} {n = suc n} (s<s p) =
  s<s (belowMaxLeft p)

belowMaxRight : ∀ {k m n} → k < n → k < maxNat m n
belowMaxRight {m = zero} p = p
belowMaxRight {m = suc m} {n = zero} ()
belowMaxRight {m = suc m} {n = suc n} z<s = z<s
belowMaxRight {m = suc m} {n = suc n} (s<s p) =
  s<s (belowMaxRight p)

-- The height is the maximum constructor depth, not total tree size.
height : ∀ {U xs} → InductiveBar U xs → Nat
height (bar-base _) = suc zero
height (bar-extend bar) = suc (height bar)
height (bar-fork left right) =
  suc (maxNat (height left) (height right))

record BoundedHit
  (U : List Bit → Set)
  (xs : List Bit)
  (α : Stream)
  (bound : Nat) : Set where
  constructor mkBoundedHit
  field
    index : Nat
    index<bound : index < bound
    prefix-in-bar : U (prefixFrom xs α index)

open BoundedHit public

-- Inductive Fan Theorem:
-- from a finite inductive-bar derivation, compute a uniform bound on the
-- prefix length needed to hit the bar along every binary stream.
--
-- The returned index may depend on the stream; the bound is the height of
-- the single finite proof tree and is independent of the stream.
inductiveFanBound :
  ∀ {U xs} →
  Monotone U →
  (bar : InductiveBar U xs) →
  (α : Stream) →
  BoundedHit U xs α (height bar)

inductiveFanBound monotone (bar-base {xs = xs} member) α =
  mkBoundedHit zero z<s member

belowPredWeaken : ∀ {m n} → suc m < n → m < suc n
belowPredWeaken (s<s p) = weakenRight p

inductiveFanBound monotone
  (bar-extend {xs = xs} {b = b} bar) α
  with inductiveFanBound monotone bar (prependStream b α)
... | mkBoundedHit zero below member =
      mkBoundedHit zero (weakenRight below) (monotone xs b member)
... | mkBoundedHit (suc n) below member =
      mkBoundedHit n (belowPredWeaken below) member

inductiveFanBound monotone
  (bar-fork {xs = xs} left right) α
  with α zero
... | bit0
  with inductiveFanBound monotone left (tailStream α)
...   | mkBoundedHit n below member =
        mkBoundedHit (suc n) (s<s (belowMaxLeft below)) member
... | bit1
  with inductiveFanBound monotone right (tailStream α)
...   | mkBoundedHit n below member =
        mkBoundedHit (suc n) (s<s (belowMaxRight below)) member

-- Root-specialized form: the computed tree height bounds all Cantor streams.
inductiveFanTheorem :
  ∀ {U} →
  Monotone U →
  (bar : InductiveBar U []) →
  (α : Stream) →
  BoundedHit U [] α (height bar)
inductiveFanTheorem = inductiveFanBound
