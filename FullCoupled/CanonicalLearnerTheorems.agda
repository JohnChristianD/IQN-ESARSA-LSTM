{-# OPTIONS
--erasure
--rewriting
--confluence-check
--no-eta-equality
--no-projection-like
--no-fast-reduce
--erased-propext
--erased-quotients
#-}

module FullCoupled.CanonicalLearnerTheorems where

-- --erased-quotients implies erased function extensionality in Agda 2.9.
-- --erased-propext provides propositional extensionality; --prop is unnecessary.
-- --erased-quotients supplies erased funext; no --prop, Cubical mode, or Glue.

open import FullCoupled.CanonicalLearnerMonolith public
open import Agda.Builtin.Erased.Funext public
open import Agda.Builtin.Erased.Propext public
open import Agda.Builtin.Erased.Quotient public

-- TypeTopology-style extensionality is explicit and erased. Quotients remain
-- available through Agda's builtin set quotient rather than a local setoid.
@0 learnerFunExt :
  (f g : Model -> Int) -> (∀ m -> f m ≡ g m) -> f ≡ g
learnerFunExt f g pointwise = funext pointwise

@0 learnerPropExt :
  (P Q : Set) ->
  Is-proposition P -> Is-proposition Q ->
  (P -> Q) -> (Q -> P) -> P ≡ Q
learnerPropExt P Q propP propQ forward backward =
  propext propP propQ forward backward

-- Lift a representative-level function once. qrec discharges every later
-- representative-independence proof from this single respectfulness premise.
@0 quotientConstantTransport :
  ∀ {a b : Level} {A : Set a} {B : Set b} {x y : A} ->
  (p : x ≡ y) -> (v : B) ->
  Agda.Builtin.Erased.Quotient.subst (λ _ -> B) p v ≡ v
quotientConstantTransport refl _ = refl

@0 quotientEqTrans :
  ∀ {b : Level} {B : Set b} {x y z : B} ->
  x ≡ y -> y ≡ z -> x ≡ z
quotientEqTrans refl yz = yz

@0 quotientLift :
  ∀ {a r b : Level} {A : Set a} {@0 R : A -> A -> Set r} {B : Set b} ->
  (f : A -> B) ->
  @0 Is-set B ->
  @0 (∀ {x y} -> R x y -> f x ≡ f y) ->
  A / R -> B
quotientLift f setB respects =
  qrec (λ _ -> _) f
    (λ {x} {y} rel ->
      quotientEqTrans (quotientConstantTransport (resp rel) (f x)) (respects rel))
    (λ _ -> setB)

@0 quotientLiftPoint :
  ∀ {a r b : Level} {A : Set a} {@0 R : A -> A -> Set r} {B : Set b} ->
  (f : A -> B) -> (@0 setB : Is-set B) ->
  (@0 respects : ∀ {x y} -> R x y -> f x ≡ f y) ->
  (x : A) -> quotientLift f setB respects [ x ] ≡ f x
quotientLiftPoint f setB respects x = refl



-- Equality symmetry remains an erased proof-level operation.
@0 quotientEqSym :
  ∀ {b : Level} {B : Set b} {x y : B} ->
  x ≡ y -> y ≡ x
quotientEqSym refl = refl

-- ============================================================================
-- INDUCTIVE BARS, BINARY FAN, AND BAR-CONTINUITY
-- ============================================================================
--
-- These are proof-relevant inductive principles.  A supplied bar derivation
-- is finite data; induction over that derivation computes a stream-dependent
-- hit and a stream-independent height bound.  No continuity axiom is assumed.

data BrouwerBit : Set where
  brouwer0 brouwer1 : BrouwerBit

BrouwerStream : Set
BrouwerStream = Nat -> BrouwerBit

tailBrouwerStream : BrouwerStream -> BrouwerStream
tailBrouwerStream α n = α (suc n)

snocBrouwer : List BrouwerBit -> BrouwerBit -> List BrouwerBit
snocBrouwer [] b = b ∷ []
snocBrouwer (x ∷ xs) b = x ∷ snocBrouwer xs b

prefixBrouwer : List BrouwerBit -> BrouwerStream -> Nat -> List BrouwerBit
prefixBrouwer xs α zero = xs
prefixBrouwer xs α (suc n) =
  prefixBrouwer (snocBrouwer xs (α zero)) (tailBrouwerStream α) n

lengthBrouwer : List BrouwerBit -> Nat
lengthBrouwer [] = zero
lengthBrouwer (_ ∷ xs) = suc (lengthBrouwer xs)

-- Relevant identity transport for the constructive bar development.
-- The learner monolith's bendRwt is erased and unsuitable here.
symBrouwer : ∀ {a : Set} {x y : a} -> x ≡ y -> y ≡ x
symBrouwer refl = refl

transBrouwer : ∀ {a : Set} {x y z : a} -> x ≡ y -> y ≡ z -> x ≡ z
transBrouwer refl yz = yz

congBrouwer :
  ∀ {a b : Set} (f : a -> b) {x y} ->
  x ≡ y -> f x ≡ f y
congBrouwer f refl = refl

substBrouwer :
  ∀ {a : Set} (P : a -> Set) {x y : a} ->
  x ≡ y -> P x -> P y
substBrouwer _ refl px = px

infixl 6 _+ᴮ_

_+ᴮ_ : Nat -> Nat -> Nat
zero +ᴮ n = n
suc m +ᴮ n = suc (m +ᴮ n)

plusZeroRightBrouwer : (n : Nat) -> n +ᴮ zero ≡ n
plusZeroRightBrouwer zero = refl
plusZeroRightBrouwer (suc n) =
  congBrouwer suc (plusZeroRightBrouwer n)

plusSucRightBrouwer : (m n : Nat) ->
  m +ᴮ suc n ≡ suc (m +ᴮ n)
plusSucRightBrouwer zero n = refl
plusSucRightBrouwer (suc m) n =
  congBrouwer suc (plusSucRightBrouwer m n)

lengthSnocBrouwer : (xs : List BrouwerBit) (b : BrouwerBit) ->
  lengthBrouwer (snocBrouwer xs b) ≡ suc (lengthBrouwer xs)
lengthSnocBrouwer [] b = refl
lengthSnocBrouwer (x ∷ xs) b =
  congBrouwer suc (lengthSnocBrouwer xs b)

lengthPrefixGeneralBrouwer :
  (xs : List BrouwerBit) (n : Nat) (α : BrouwerStream) ->
  lengthBrouwer (prefixBrouwer xs α n) ≡
  lengthBrouwer xs +ᴮ n
lengthPrefixGeneralBrouwer xs zero α =
  symBrouwer (plusZeroRightBrouwer (lengthBrouwer xs))
lengthPrefixGeneralBrouwer xs (suc n) α =
  transBrouwer
    (lengthPrefixGeneralBrouwer (snocBrouwer xs (α zero)) n
      (tailBrouwerStream α))
    (transBrouwer
      (congBrouwer (λ k -> k +ᴮ n)
        (lengthSnocBrouwer xs (α zero)))
      (symBrouwer
        (plusSucRightBrouwer (lengthBrouwer xs) n)))

lengthPrefixBrouwer :
  (n : Nat) (α : BrouwerStream) ->
  lengthBrouwer (prefixBrouwer [] α n) ≡ n
lengthPrefixBrouwer n α = lengthPrefixGeneralBrouwer [] n α

prefixAtOwnLengthBrouwer :
  (n : Nat) (α : BrouwerStream) ->
  prefixBrouwer [] α (lengthBrouwer (prefixBrouwer [] α n)) ≡
  prefixBrouwer [] α n
prefixAtOwnLengthBrouwer n α =
  substBrouwer
    (λ k -> prefixBrouwer [] α k ≡ prefixBrouwer [] α n)
    (symBrouwer (lengthPrefixBrouwer n α))
    refl

-- The two-premise constructor is the inductive binary fan rule.
data InductiveBar (U : List BrouwerBit -> Set) : List BrouwerBit -> Set where
  bar-hit :
    ∀ {xs} -> U xs -> InductiveBar U xs

  bar-fork :
    ∀ {xs} ->
    InductiveBar U (snocBrouwer xs brouwer0) ->
    InductiveBar U (snocBrouwer xs brouwer1) ->
    InductiveBar U xs

infix 4 _<ᴮ_

data _<ᴮ_ : Nat -> Nat -> Set where
  zero<successor : ∀ {n} -> zero <ᴮ suc n
  successor<successor :
    ∀ {m n} -> m <ᴮ n -> suc m <ᴮ suc n

maxBrouwerNat : Nat -> Nat -> Nat
maxBrouwerNat zero n = n
maxBrouwerNat (suc m) zero = suc m
maxBrouwerNat (suc m) (suc n) = suc (maxBrouwerNat m n)

belowMaxBrouwerLeft :
  ∀ {k m n} -> k <ᴮ m -> k <ᴮ maxBrouwerNat m n
belowMaxBrouwerLeft {m = zero} ()
belowMaxBrouwerLeft {m = suc m} {n = zero} p = p
belowMaxBrouwerLeft {m = suc m} {n = suc n} zero<successor =
  zero<successor
belowMaxBrouwerLeft {m = suc m} {n = suc n} (successor<successor p) =
  successor<successor (belowMaxBrouwerLeft p)

belowMaxBrouwerRight :
  ∀ {k m n} -> k <ᴮ n -> k <ᴮ maxBrouwerNat m n
belowMaxBrouwerRight {m = zero} p = p
belowMaxBrouwerRight {m = suc m} {n = zero} ()
belowMaxBrouwerRight {m = suc m} {n = suc n} zero<successor =
  zero<successor
belowMaxBrouwerRight {m = suc m} {n = suc n} (successor<successor p) =
  successor<successor (belowMaxBrouwerRight p)

inductiveBarHeight : ∀ {U xs} -> InductiveBar U xs -> Nat
inductiveBarHeight (bar-hit _) = suc zero
inductiveBarHeight (bar-fork left right) =
  suc (maxBrouwerNat (inductiveBarHeight left) (inductiveBarHeight right))

record BoundedBarHit
  (U : List BrouwerBit -> Set)
  (xs : List BrouwerBit)
  (α : BrouwerStream)
  (bound : Nat) : Set where
  no-eta-equality; pattern
  constructor mkBoundedBarHit
  field
    barHitIndex : Nat
    barHitBound : barHitIndex <ᴮ bound
    barHitMember : U (prefixBrouwer xs α barHitIndex)

open BoundedBarHit public

-- Splitting a stream into head and tail is definitionally visible in
-- prefixes once the head equation is supplied explicitly.
prefixBrouwerStep :
  ∀ {xs α b n} ->
  α zero ≡ b ->
  prefixBrouwer xs α (suc n) ≡
  prefixBrouwer (snocBrouwer xs b) (tailBrouwerStream α) n
prefixBrouwerStep refl = refl

-- Inductive Fan Theorem, with a computed bound equal to bar-tree height.
inductiveFanBound :
  ∀ {U xs} ->
  (bar : InductiveBar U xs) ->
  (α : BrouwerStream) ->
  BoundedBarHit U xs α (inductiveBarHeight bar)
inductiveFanBound (bar-hit member) α =
  mkBoundedBarHit zero zero<successor member
inductiveFanBound {U = U} (bar-fork {xs = xs} left right) α =
  choose (α zero) refl
  where
    choose :
      (b : BrouwerBit) ->
      α zero ≡ b ->
      BoundedBarHit U xs α
        (suc (maxBrouwerNat (inductiveBarHeight left) (inductiveBarHeight right)))
    choose brouwer0 headEq with inductiveFanBound left (tailBrouwerStream α)
    ... | mkBoundedBarHit n below member =
      mkBoundedBarHit (suc n)
        (successor<successor (belowMaxBrouwerLeft below))
        (substBrouwer _
          (symBrouwer (prefixBrouwerStep {xs = xs} {α = α} {b = brouwer0} headEq))
          member)
    choose brouwer1 headEq with inductiveFanBound right (tailBrouwerStream α)
    ... | mkBoundedBarHit n below member =
      mkBoundedBarHit (suc n)
        (successor<successor (belowMaxBrouwerRight below))
        (substBrouwer _
          (symBrouwer (prefixBrouwerStep {xs = xs} {α = α} {b = brouwer1} headEq))
          member)


inductiveBarMeetsEveryStream :
  ∀ {U xs} ->
  (bar : InductiveBar U xs) ->
  (α : BrouwerStream) ->
  Exists Nat (λ n -> U (prefixBrouwer xs α n))
inductiveBarMeetsEveryStream bar α =
  witness (barHitIndex hit) (barHitMember hit)
  where
    hit : BoundedBarHit _ _ α (inductiveBarHeight bar)
    hit = inductiveFanBound bar α

-- A function is bar-continuous when its determining finite prefixes form
-- an inductive bar.  This is evidence about one function, not an axiom that
-- every function on Cantor space is continuous.
determinesBrouwerPrefix :
  (BrouwerStream -> Nat) -> List BrouwerBit -> Set
determinesBrouwerPrefix f xs =
  ∀ α β ->
    prefixBrouwer [] α (lengthBrouwer xs) ≡ xs ->
    prefixBrouwer [] β (lengthBrouwer xs) ≡ xs ->
    f α ≡ f β

BrouwerBarContinuous : (BrouwerStream -> Nat) -> Set
BrouwerBarContinuous f = InductiveBar (determinesBrouwerPrefix f) []

brouwerContinuityFromInductiveBar :
  (f : BrouwerStream -> Nat) ->
  (bar : BrouwerBarContinuous f) ->
  (α : BrouwerStream) ->
  BoundedBarHit (determinesBrouwerPrefix f) [] α (inductiveBarHeight bar)
brouwerContinuityFromInductiveBar f bar α = inductiveFanBound bar α

-- An explicit per-sequence modulus, extracted from the bar hit.  The
-- equality of prefixes is enough to transport the determining-prefix proof.
brouwerContinuityModulus :
  (f : BrouwerStream -> Nat) ->
  (bar : BrouwerBarContinuous f) ->
  (α : BrouwerStream) ->
  Σ Nat (λ n -> ∀ β ->
    prefixBrouwer [] α n ≡ prefixBrouwer [] β n ->
    f α ≡ f β)
brouwerContinuityModulus f bar α = Agda.Builtin.Sigma._,_ (barHitIndex hit) local
  where
    hit : BoundedBarHit (determinesBrouwerPrefix f) [] α
            (inductiveBarHeight bar)
    hit = inductiveFanBound bar α

    local : ∀ β ->
      prefixBrouwer [] α (barHitIndex hit) ≡
      prefixBrouwer [] β (barHitIndex hit) ->
      f α ≡ f β
    local β samePrefix =
      barHitMember hit α β prefixIsExtended betaPrefixIsExtended
      where
        n : Nat
        n = barHitIndex hit

        prefixIsExtended :
          prefixBrouwer [] α (lengthBrouwer (prefixBrouwer [] α n)) ≡
          prefixBrouwer [] α n
        prefixIsExtended = prefixAtOwnLengthBrouwer n α

        betaPrefixIsExtended :
          prefixBrouwer [] β (lengthBrouwer (prefixBrouwer [] α n)) ≡
          prefixBrouwer [] α n
        betaPrefixIsExtended =
          transBrouwer
            (substBrouwer
              (λ k -> prefixBrouwer [] β k ≡ prefixBrouwer [] β n)
              (symBrouwer (lengthPrefixBrouwer n α))
              refl)
            (symBrouwer samePrefix)

-- A relative-prefix form of Brouwer's thesis for binary bars.  Here
-- f returns the additional number of bits after the supplied prefix; this
-- avoids importing any continuity axiom or function-extensionality principle.
prependBrouwerBit : BrouwerBit -> BrouwerStream -> BrouwerStream
prependBrouwerBit b α zero = b
prependBrouwerBit b α (suc n) = α n

prependBrouwerList : List BrouwerBit -> BrouwerStream -> BrouwerStream
prependBrouwerList [] α = α
prependBrouwerList (b ∷ xs) α =
  prependBrouwerBit b (prependBrouwerList xs α)

BrouwerDeterminesAfter :
  (BrouwerStream -> Nat) -> List BrouwerBit -> Set
BrouwerDeterminesAfter f xs =
  ∀ α β ->
    f (prependBrouwerList xs α) ≡
    f (prependBrouwerList xs β)

BrouwerRelativeBarContinuous : (BrouwerStream -> Nat) -> Set
BrouwerRelativeBarContinuous f =
  InductiveBar (BrouwerDeterminesAfter f) []

BrouwerRelativeBarWitness :
  (List BrouwerBit -> Set) ->
  (BrouwerStream -> Nat) ->
  Set
BrouwerRelativeBarWitness U f =
  ∀ xs α ->
    U (prefixBrouwer xs α (f (prependBrouwerList xs α)))

-- If every continuation reaches U at exactly n additional bits, induction
-- over those n binary choices constructs an inductive bar at xs.
barFromRelativeLevel :
  ∀ {U xs} ->
  (n : Nat) ->
  (∀ α -> U (prefixBrouwer xs α n)) ->
  InductiveBar U xs
barFromRelativeLevel zero every =
  bar-hit (every (λ _ -> brouwer0))
barFromRelativeLevel (suc n) every =
  bar-fork
    (barFromRelativeLevel n (λ α -> every (prependBrouwerBit brouwer0 α)))
    (barFromRelativeLevel n (λ α -> every (prependBrouwerBit brouwer1 α)))

brouwerThesisAtPrefix :
  ∀ {U f xs} ->
  BrouwerRelativeBarWitness U f ->
  InductiveBar (BrouwerDeterminesAfter f) xs ->
  InductiveBar U xs
brouwerThesisAtPrefix {U} {f} {xs} witness (bar-hit determines) =
  barFromRelativeLevel bound
    (λ α ->
      substBrouwer
        (λ n -> U (prefixBrouwer xs α n))
        (determines α zeroStream)
        (witness xs α))
  where
    zeroStream : BrouwerStream
    zeroStream _ = brouwer0

    bound : Nat
    bound = f (prependBrouwerList xs zeroStream)
brouwerThesisAtPrefix witness (bar-fork left right) =
  bar-fork
    (brouwerThesisAtPrefix witness left)
    (brouwerThesisAtPrefix witness right)

brouwerThesisForRelativeBarContinuousWitnesses :
  (U : List BrouwerBit -> Set) ->
  (f : BrouwerStream -> Nat) ->
  BrouwerRelativeBarWitness U f ->
  BrouwerRelativeBarContinuous f ->
  InductiveBar U []
brouwerThesisForRelativeBarContinuousWitnesses U f witness bar =
  brouwerThesisAtPrefix witness bar

-- ============================================================================
-- GENERAL INDUCTIVE BARS AND BROUWER'S THESIS
-- ============================================================================
--
-- Arbitrary-alphabet, absolute-prefix form: from an inductive bar of
-- determining prefixes, monotonicity, and an explicit prefix witness,
-- structurally construct an inductive bar for the target predicate.

appendBrouwerGeneral : ∀ {A : Set} -> List A -> List A -> List A
appendBrouwerGeneral [] ys = ys
appendBrouwerGeneral (x ∷ xs) ys = x ∷ appendBrouwerGeneral xs ys

snocBrouwerGeneral : ∀ {A : Set} -> List A -> A -> List A
snocBrouwerGeneral xs x = appendBrouwerGeneral xs (x ∷ [])

lengthBrouwerGeneral : ∀ {A : Set} -> List A -> Nat
lengthBrouwerGeneral [] = zero
lengthBrouwerGeneral (_ ∷ xs) = suc (lengthBrouwerGeneral xs)

tailBrouwerGeneral : ∀ {A : Set} -> (Nat -> A) -> Nat -> A
tailBrouwerGeneral α n = α (suc n)

prefixBrouwerGeneral : ∀ {A : Set} -> Nat -> (Nat -> A) -> List A
prefixBrouwerGeneral zero α = []
prefixBrouwerGeneral (suc n) α =
  α zero ∷ prefixBrouwerGeneral n (tailBrouwerGeneral α)

extendsBrouwerGeneral :
  ∀ {A : Set} -> (Nat -> A) -> List A -> Set
extendsBrouwerGeneral α [] = ⊤
extendsBrouwerGeneral α (a ∷ xs) =
  (α zero ≡ a) ×
  extendsBrouwerGeneral (tailBrouwerGeneral α) xs

padBrouwerGeneral : ∀ {A : Set} -> A -> List A -> Nat -> A
padBrouwerGeneral a [] n = a
padBrouwerGeneral a (x ∷ xs) zero = x
padBrouwerGeneral a (x ∷ xs) (suc n) = padBrouwerGeneral a xs n

padExtendsBrouwerGeneral :
  ∀ {A : Set} (a : A) (xs : List A) ->
  extendsBrouwerGeneral (padBrouwerGeneral a xs) xs
padExtendsBrouwerGeneral a [] = tt
padExtendsBrouwerGeneral a (x ∷ xs) =
  refl , padExtendsBrouwerGeneral a xs

extendsAppendBrouwerGeneral :
  ∀ {A : Set} (α : Nat -> A) (xs ys : List A) ->
  extendsBrouwerGeneral α (appendBrouwerGeneral xs ys) ->
  extendsBrouwerGeneral α xs
extendsAppendBrouwerGeneral α [] ys ext = tt
extendsAppendBrouwerGeneral α (x ∷ xs) ys (headEq , tailExt) =
  headEq ,
  extendsAppendBrouwerGeneral (tailBrouwerGeneral α) xs ys tailExt

appendRightNeutralBrouwerGeneral :
  ∀ {A : Set} (xs : List A) ->
  appendBrouwerGeneral xs [] ≡ xs
appendRightNeutralBrouwerGeneral [] = refl
appendRightNeutralBrouwerGeneral (x ∷ xs) =
  congBrouwer (x ∷_) (appendRightNeutralBrouwerGeneral xs)

appendAssocBrouwerGeneral :
  ∀ {A : Set} (xs ys zs : List A) ->
  appendBrouwerGeneral (appendBrouwerGeneral xs ys) zs ≡
  appendBrouwerGeneral xs (appendBrouwerGeneral ys zs)
appendAssocBrouwerGeneral [] ys zs = refl
appendAssocBrouwerGeneral (x ∷ xs) ys zs =
  congBrouwer (x ∷_) (appendAssocBrouwerGeneral xs ys zs)

infix 4 _≤ᴳ_

data _≤ᴳ_ : Nat -> Nat -> Set where
  zero≤general : ∀ {n} -> zero ≤ᴳ n
  suc≤general : ∀ {m n} -> m ≤ᴳ n -> suc m ≤ᴳ suc n

≤ᴳ-refl : ∀ n -> n ≤ᴳ n
≤ᴳ-refl zero = zero≤general
≤ᴳ-refl (suc n) = suc≤general (≤ᴳ-refl n)

≤ᴳ-weakenRight : ∀ {m n} -> m ≤ᴳ n -> m ≤ᴳ suc n
≤ᴳ-weakenRight zero≤general = zero≤general
≤ᴳ-weakenRight (suc≤general p) = suc≤general (≤ᴳ-weakenRight p)

lengthRightAppendBrouwerGeneral :
  ∀ {A : Set} (xs ys : List A) ->
  lengthBrouwerGeneral ys ≤ᴳ
  lengthBrouwerGeneral (appendBrouwerGeneral xs ys)
lengthRightAppendBrouwerGeneral [] ys = ≤ᴳ-refl (lengthBrouwerGeneral ys)
lengthRightAppendBrouwerGeneral (x ∷ xs) ys =
  ≤ᴳ-weakenRight (lengthRightAppendBrouwerGeneral xs ys)

transportLeBrouwer :
  ∀ {m n k} -> m ≡ n -> n ≤ᴳ k -> m ≤ᴳ k
transportLeBrouwer refl le = le

decomposePrefixBrouwerGeneral :
  ∀ {A : Set} (α : Nat -> A) (xs : List A) (n : Nat) ->
  extendsBrouwerGeneral α xs ->
  n ≤ᴳ lengthBrouwerGeneral xs ->
  Exists (List A)
    (λ ys -> appendBrouwerGeneral (prefixBrouwerGeneral n α) ys ≡ xs)
decomposePrefixBrouwerGeneral α xs zero ext zero≤general =
  witness xs refl
decomposePrefixBrouwerGeneral α [] (suc n) ext ()
decomposePrefixBrouwerGeneral α (a ∷ xs) (suc n)
  (headEq , tailExt) (suc≤general le)
  with decomposePrefixBrouwerGeneral
         (tailBrouwerGeneral α) xs n tailExt le
... | witness ys suffixEq =
  witness ys
    (transBrouwer
      (congBrouwer (α zero ∷_) suffixEq)
      (congBrouwer (λ b -> b ∷ xs) headEq))

GeneralMonotoneBar : ∀ {A : Set} -> (List A -> Set) -> Set
GeneralMonotoneBar U =
  ∀ xs ys -> U xs -> U (appendBrouwerGeneral xs ys)

data GeneralInductiveBar {A : Set}
  (U : List A -> Set) : List A -> Set where
  general-bar-hit :
    ∀ {xs} -> U xs -> GeneralInductiveBar U xs
  general-bar-step :
    ∀ {xs} ->
    ((a : A) -> GeneralInductiveBar U (snocBrouwerGeneral xs a)) ->
    GeneralInductiveBar U xs

generalBarExtend :
  ∀ {A : Set} (U : List A -> Set) ->
  GeneralMonotoneBar U ->
  (xs : List A) (a : A) ->
  GeneralInductiveBar U xs ->
  GeneralInductiveBar U (snocBrouwerGeneral xs a)
generalBarExtend U mono xs a (general-bar-hit member) =
  general-bar-hit (mono xs (a ∷ []) member)
generalBarExtend U mono xs a (general-bar-step next) = next a

barFromLevelBrouwerGeneral :
  ∀ {A : Set} (U : List A -> Set) (xs : List A) (n : Nat) ->
  ((ys : List A) ->
    lengthBrouwerGeneral ys ≡ n ->
    U (appendBrouwerGeneral xs ys)) ->
  GeneralInductiveBar U xs
barFromLevelBrouwerGeneral U xs zero every =
  general-bar-hit
    (substBrouwer U
      (appendRightNeutralBrouwerGeneral xs)
      (every [] refl))
barFromLevelBrouwerGeneral U xs (suc n) every =
  general-bar-step
    (λ a ->
      barFromLevelBrouwerGeneral U (snocBrouwerGeneral xs a) n
        (λ ys lenEq ->
          substBrouwer U
            (symBrouwer (appendAssocBrouwerGeneral xs (a ∷ []) ys))
            (every (a ∷ ys) (congBrouwer suc lenEq))))

generalDeterminingPrefixes :
  ∀ {A : Set} ->
  (f : (Nat -> A) -> Nat) ->
  List A -> Set
generalDeterminingPrefixes f xs =
  ∀ α β ->
    extendsBrouwerGeneral α xs ->
    extendsBrouwerGeneral β xs ->
    f α ≡ f β

generalBrouwerBarContinuous :
  ∀ {A : Set} -> ((Nat -> A) -> Nat) -> Set
generalBrouwerBarContinuous f =
  GeneralInductiveBar (generalDeterminingPrefixes f) []

generalBrouwerWitness :
  ∀ {A : Set} ->
  (U : List A -> Set) ->
  ((Nat -> A) -> Nat) ->
  Set
generalBrouwerWitness U f =
  ∀ α -> U (prefixBrouwerGeneral (f α) α)

generalBrouwerThesisAtPrefix :
  ∀ {A : Set} {U : List A -> Set}
    {f : (Nat -> A) -> Nat} {xs : List A} ->
  GeneralMonotoneBar U ->
  generalBrouwerWitness U f ->
  GeneralInductiveBar (generalDeterminingPrefixes f) xs ->
  GeneralInductiveBar U xs
generalBrouwerThesisAtPrefix {A = A} {U = U} {f = f} {xs = xs}
  mono wit (general-bar-hit determines) =
  general-bar-step next
  where
    claim :
      (a : A) (ys : List A) ->
      lengthBrouwerGeneral ys ≡ f (padBrouwerGeneral a xs) ->
      U (appendBrouwerGeneral xs ys)
    claim a ys lenEq =
      substBrouwer U decompositionEq
        (mono (prefixBrouwerGeneral (f α) α) suffix (wit α))
      where
        root : List A
        root = appendBrouwerGeneral xs ys

        α : Nat -> A
        α = padBrouwerGeneral a root

        determinesEq :
          f α ≡ f (padBrouwerGeneral a xs)
        determinesEq =
          determines α (padBrouwerGeneral a xs)
            (extendsAppendBrouwerGeneral α xs ys
              (padExtendsBrouwerGeneral a root))
            (padExtendsBrouwerGeneral a xs)

        fAlphaEqLength :
          f α ≡ lengthBrouwerGeneral ys
        fAlphaEqLength = transBrouwer determinesEq (symBrouwer lenEq)

        bounded :
          f α ≤ᴳ lengthBrouwerGeneral root
        bounded =
          transportLeBrouwer fAlphaEqLength
            (lengthRightAppendBrouwerGeneral xs ys)

        decomposition :
          Exists (List A)
            (λ suffix ->
              appendBrouwerGeneral (prefixBrouwerGeneral (f α) α) suffix
                ≡ root)
        decomposition =
          decomposePrefixBrouwerGeneral α root (f α)
            (padExtendsBrouwerGeneral a root) bounded

        suffix : List A
        suffix = Exists.val decomposition

        decompositionEq :
          appendBrouwerGeneral (prefixBrouwerGeneral (f α) α) suffix
            ≡ root
        decompositionEq = Exists.prf decomposition

    next :
      (a : A) -> GeneralInductiveBar U (snocBrouwerGeneral xs a)
    next a =
      generalBarExtend U mono xs a
        (barFromLevelBrouwerGeneral U xs
          (f (padBrouwerGeneral a xs))
          (claim a))
generalBrouwerThesisAtPrefix mono wit (general-bar-step next) =
  general-bar-step
    (λ a -> generalBrouwerThesisAtPrefix mono wit (next a))

generalBrouwerThesis :
  ∀ {A : Set} (U : List A -> Set) ->
  GeneralMonotoneBar U ->
  (f : (Nat -> A) -> Nat) ->
  generalBrouwerBarContinuous f ->
  generalBrouwerWitness U f ->
  GeneralInductiveBar U []
generalBrouwerThesis U mono f continuous wit =
  generalBrouwerThesisAtPrefix mono wit continuous

-- Reflection may use only this closed list of global proof rules.  The
-- actual Agda conversion rules remain the separate REWRITE manifest in the
-- learner monolith.  Candidate applications below are checked by the kernel.
globalReflectedProofWhitelist : List Name
globalReflectedProofWhitelist =
    quote BrouwerBit
  ∷ quote brouwer0
  ∷ quote brouwer1
  ∷ quote BrouwerStream
  ∷ quote InductiveBar
  ∷ quote bar-hit
  ∷ quote bar-fork
  ∷ quote _<ᴮ_
  ∷ quote zero<successor
  ∷ quote successor<successor
  ∷ quote BoundedBarHit
  ∷ quote mkBoundedBarHit
  ∷ quote GeneralInductiveBar
  ∷ quote general-bar-hit
  ∷ quote general-bar-step
  ∷ quote _≤ᴳ_
  ∷ quote zero≤general
  ∷ quote suc≤general
  ∷ quote split2Spec
  ∷ quote splitNat2Spec
  ∷ quote splitBool2Spec
  ∷ quote iterativeChadMulFanoutRegression
  ∷ quote symBrouwer
  ∷ quote substBrouwer
  ∷ quote prefixBrouwerStep
  ∷ quote belowMaxBrouwerLeft
  ∷ quote belowMaxBrouwerRight
  ∷ quote inductiveBarHeight
  ∷ quote inductiveBarMeetsEveryStream
  ∷ quote inductiveFanBound
  ∷ quote determinesBrouwerPrefix
  ∷ quote brouwerContinuityFromInductiveBar
  ∷ quote brouwerContinuityModulus
  ∷ quote prependBrouwerBit
  ∷ quote prependBrouwerList
  ∷ quote BrouwerDeterminesAfter
  ∷ quote BrouwerRelativeBarContinuous
  ∷ quote BrouwerRelativeBarWitness
  ∷ quote barFromRelativeLevel
  ∷ quote brouwerThesisAtPrefix
  ∷ quote brouwerThesisForRelativeBarContinuousWitnesses
  ∷ quote transBrouwer
  ∷ quote congBrouwer
  ∷ quote appendBrouwerGeneral
  ∷ quote snocBrouwerGeneral
  ∷ quote lengthBrouwerGeneral
  ∷ quote tailBrouwerGeneral
  ∷ quote prefixBrouwerGeneral
  ∷ quote extendsBrouwerGeneral
  ∷ quote padBrouwerGeneral
  ∷ quote padExtendsBrouwerGeneral
  ∷ quote extendsAppendBrouwerGeneral
  ∷ quote appendRightNeutralBrouwerGeneral
  ∷ quote appendAssocBrouwerGeneral
  ∷ quote ≤ᴳ-refl
  ∷ quote ≤ᴳ-weakenRight
  ∷ quote lengthRightAppendBrouwerGeneral
  ∷ quote transportLeBrouwer
  ∷ quote decomposePrefixBrouwerGeneral
  ∷ quote GeneralMonotoneBar
  ∷ quote GeneralInductiveBar
  ∷ quote generalBarExtend
  ∷ quote barFromLevelBrouwerGeneral
  ∷ quote generalDeterminingPrefixes
  ∷ quote generalBrouwerBarContinuous
  ∷ quote generalBrouwerWitness
  ∷ quote generalBrouwerThesisAtPrefix
  ∷ quote generalBrouwerThesis
  ∷ []

-- Automatic rules have all their explicit inputs recoverable from the goal.
-- Other whitelisted rules remain available through reflectedRewriteUsing,
-- where callers supply the arguments explicitly.
globalReflectedAutoProofWhitelist : List Name
globalReflectedAutoProofWhitelist =
    quote split2Spec
  ∷ quote splitNat2Spec
  ∷ quote splitBool2Spec
  ∷ quote iterativeChadMulFanoutRegression
  ∷ quote inductiveFanBound
  ∷ quote brouwerContinuityFromInductiveBar
  ∷ []

-- Reflected representative rewriting.
--
-- The macro searches the local telescope for either:
--   * a proof of the requested equality itself;
--   * a representative relation proof r, yielding resp r; or
--   * the reverse of resp r.
--
-- Every candidate is checked against the actual goal by Agda's kernel.
-- Reflection only builds candidates; it does not trust syntactic matching
-- or introduce a new equality principle.
module ReflectedRewrite where

  private
    instance
      iIsStringRefl : IsString ReflString
      iIsStringRefl .IsString.Constraint _ = ⊤
      iIsStringRefl .IsString.fromString s = s

  open FullCoupled.CanonicalLearnerMonolith.ReflectionAPI
    renaming (Type to ReflType; abs to reflAbs; pi to reflPi)

  infixl 1 _>>=R_
  _>>=R_ :
    ∀ {a b : Level} {A : Set a} {B : Set b} ->
    TC A -> (A -> TC B) -> TC B
  _>>=R_ = bindTC

  -- Make the erased quotient relation explicit in the reflected spine.
  -- This avoids asking Agda to infer an erased relation parameter from
  -- quotient equality, where that information is intentionally irrelevant.
  @0 quotientRespExplicit :
    ∀ {a r : Level} {A : Set a} ->
    (@0 R : A -> A -> Set r) -> (x y : A) ->
    R x y -> [ x ] ≡ [ y ]
  quotientRespExplicit {A = A} R x y relation =
    resp {A = A} {R = R} {x = x} {y = y} relation

  reverseArgs : List (Arg Term) -> List (Arg Term)
  reverseArgs args = reverseAcc args []
    where
      reverseAcc :
        List (Arg Term) -> List (Arg Term) -> List (Arg Term)
      reverseAcc [] acc = acc
      reverseAcc (arg info term ∷ rest) acc =
        reverseAcc rest (arg info term ∷ acc)

  isVisible : ArgInfo -> Bool
  isVisible (arg-info visible _) = True
  isVisible (arg-info hidden _) = False
  isVisible (arg-info instance′ _) = False

  applyExplicit : Name -> List Term -> ReflType -> Term
  applyExplicit fn explicitArgs ty = def fn (collect ty explicitArgs [])
    where
      collect :
        ReflType -> List Term -> List (Arg Term) -> List (Arg Term)
      collect (reflPi (arg info _) (reflAbs _ codomain)) supplied revArgs
        with isVisible info | supplied
      ... | True  | [] =
        collect codomain [] (arg info unknown ∷ revArgs)
      ... | True  | term ∷ terms =
        collect codomain terms (arg info term ∷ revArgs)
      ... | False | _ =
        collect codomain supplied (arg info unknown ∷ revArgs)
      collect _ _ revArgs = reverseArgs revArgs

  applyByName : Name -> List Term -> TC Term
  applyByName fn args =
    withReconstructed True (getType fn) >>=R λ ty ->
      returnTC (applyExplicit fn args ty)

  respTermFromType : Nat -> Term -> TC Term
  respTermFromType index (var relationIndex (arg _ x ∷ arg _ y ∷ [])) =
    applyByName (quote quotientRespExplicit)
      (var relationIndex [] ∷ x ∷ y ∷ var index [] ∷ [])
  respTermFromType index (def relationName (arg _ x ∷ arg _ y ∷ [])) =
    applyByName (quote quotientRespExplicit)
      (def relationName [] ∷ x ∷ y ∷ var index [] ∷ [])
  respTermFromType index (con relationName (arg _ x ∷ arg _ y ∷ [])) =
    applyByName (quote quotientRespExplicit)
      (con relationName [] ∷ x ∷ y ∷ var index [] ∷ [])
  respTermFromType _ _ =
    typeError
      (strErr "reflectedRewrite: witness type is not a binary relation application" ∷ [])

  respTerm : Nat -> TC Term
  respTerm index =
    inferType (var index []) >>=R λ witnessType ->
      respTermFromType index witnessType

  solveWith : Term -> Term -> TC ⊤
  solveWith candidate hole =
    withReconstructed True
      (inferType hole >>=R λ target ->
       checkType candidate target >>=R λ checked ->
       unify hole checked)


  tryExact : Nat -> Term -> TC ⊤
  tryExact index hole =
    solveWith (var index []) hole

  tryResp : Nat -> Term -> TC ⊤
  tryResp index hole =
    respTerm index >>=R λ candidate ->
      solveWith candidate hole

  trySymResp : Nat -> Term -> TC ⊤
  trySymResp index hole =
    respTerm index >>=R λ candidate ->
      applyByName (quote quotientEqSym) (candidate ∷ []) >>=R λ reversed ->
        solveWith reversed hole

  tryCandidate : Nat -> Term -> TC ⊤
  tryCandidate index hole =
    catchTC
      (tryExact index hole)
      (catchTC
        (tryResp index hole)
        (trySymResp index hole))

  reverseTelescope : Telescope -> Telescope
  reverseTelescope telescope = reverseAcc telescope []
    where
      reverseAcc : Telescope -> Telescope -> Telescope
      reverseAcc [] acc = acc
      reverseAcc (entry ∷ rest) acc = reverseAcc rest (entry ∷ acc)

  searchContext : Nat -> Telescope -> Term -> TC ⊤
  tryGlobalProofRules : List Name -> Term -> TC ⊤
  tryGlobalProofRules [] _ =
    typeError
      (strErr "reflectedRewrite: no local witness or whitelisted global proof rule matches this goal" ∷ [])
  tryGlobalProofRules (rule ∷ rules) hole =
    catchTC
      (applyByName rule [] >>=R λ candidate -> solveWith candidate hole)
      (tryGlobalProofRules rules hole)

  searchContext _ [] hole =
    tryGlobalProofRules globalReflectedAutoProofWhitelist hole
  searchContext index (_ ∷ rest) hole =
    catchTC
      (tryCandidate index hole)
      (searchContext (suc index) rest hole)

  isWhitelistedProofTerm : Term -> Bool
  isWhitelistedProofTerm (def nm _) = nameMember nm globalReflectedProofWhitelist
  isWhitelistedProofTerm (con nm _) = nameMember nm globalReflectedProofWhitelist
  isWhitelistedProofTerm _ = False

  macro
    -- Explicit application path for parameterized global proof rules.  The
    -- closed whitelist is checked before the kernel checks the candidate.
    reflectedRewriteUsing : Term -> Term -> TC ⊤
    reflectedRewriteUsing candidate hole =
      workOnTypes
        (if isWhitelistedProofTerm candidate
           then solveWith candidate hole
           else typeError
             (strErr "reflectedRewriteUsing: global proof term is not whitelisted" ∷ []))

    reflectedRewrite : Term -> TC ⊤
    reflectedRewrite hole =
      workOnTypes
        (withReconstructed True
          (getContext >>=R λ context ->
            searchContext zero (reverseTelescope context) hole))

open ReflectedRewrite public

-- Regression checks: forward and reverse representative witnesses both
-- elaborate through the builtin quotient constructor's erased resp proof.
@0 reflectedRewriteForwardCheck :
  ∀ {a r : Level} {A : Set a} {@0 R : A -> A -> Set r} {x y : A} ->
  R x y -> [ x ] ≡ [ y ]
reflectedRewriteForwardCheck relation = reflectedRewrite

@0 reflectedRewriteBackwardCheck :
  ∀ {a r : Level} {A : Set a} {@0 R : A -> A -> Set r} {x y : A} ->
  R y x -> [ x ] ≡ [ y ]
reflectedRewriteBackwardCheck relation = reflectedRewrite

-- These checks force the tactic to consult the global whitelist after its
-- local-telescope search fails.  Each candidate is still kernel-checked.
@0 reflectedFanBoundRegression :
  ∀ {U xs} (bar : InductiveBar U xs) (α : BrouwerStream) ->
  BoundedBarHit U xs α (inductiveBarHeight bar)
reflectedFanBoundRegression bar α = reflectedRewrite

@0 reflectedBrouwerModulusRegression :
  (f : BrouwerStream -> Nat) ->
  (bar : BrouwerBarContinuous f) ->
  (α : BrouwerStream) ->
  Σ Nat (λ n -> ∀ β ->
    prefixBrouwer [] α n ≡ prefixBrouwer [] β n ->
    f α ≡ f β)
reflectedBrouwerModulusRegression f bar α =
  reflectedRewriteUsing (brouwerContinuityModulus f bar α)

@0 reflectedBarMeetsEveryStreamRegression :
  ∀ {U xs} (bar : InductiveBar U xs) (α : BrouwerStream) ->
  Exists Nat (λ n -> U (prefixBrouwer xs α n))
reflectedBarMeetsEveryStreamRegression bar α =
  reflectedRewriteUsing (inductiveBarMeetsEveryStream bar α)

@0 reflectedBrouwerThesisRegression :
  (U : List BrouwerBit -> Set) ->
  (f : BrouwerStream -> Nat) ->
  BrouwerRelativeBarWitness U f ->
  BrouwerRelativeBarContinuous f ->
  InductiveBar U []
reflectedBrouwerThesisRegression U f witness bar =
  reflectedRewriteUsing (brouwerThesisForRelativeBarContinuousWitnesses U f witness bar)

@0 reflectedGeneralBrouwerThesisRegression :
  ∀ {A : Set} (U : List A -> Set) ->
  GeneralMonotoneBar U ->
  (f : (Nat -> A) -> Nat) ->
  generalBrouwerBarContinuous f ->
  generalBrouwerWitness U f ->
  GeneralInductiveBar U []
reflectedGeneralBrouwerThesisRegression U mono f bar wit =
  reflectedRewriteUsing (generalBrouwerThesis U mono f bar wit)

@0 reflectedChadMulFanoutRegression :
  cotangentWorklist
    (CotFuelSuc (CotFuelSuc (CotFuelSuc CotFuelZero)))
    (0 ∷ [])
    ((TapeMul (TapeVar CotIndexZero) (TapeVar CotIndexZero) 3 3 , 1) ∷ [])
    ≡ (6 ∷ [])
reflectedChadMulFanoutRegression = reflectedRewrite

-- Model-specific proof layer. Shared rewriting, postulates, SMN,
-- dependent choice, affine logic, impredicativity, and reflection remain
-- in the learner module. Brouwer continuity principles remain hypotheses
-- of their own domain-specific developments, not global RNN axioms.

-- One compile-time certificate validates runtime closure, registered
-- rewrites, SMN/DDC semantics, and affine use for every declared root.
@0 learnerBendCertificate : BendCertificate
learnerBendCertificate = deriveBend

stepTrajectoryDC :
  (stepFn : Model -> Model) ->
  (m0 : Model) ->
  Exists (Nat -> Model)
    (\ seqFn -> AffPair (seqFn zero ≡ m0)
      (∀ n -> seqFn (suc n) ≡ stepFn (seqFn n)))
stepTrajectoryDC stepFn m0 =
  dcNat (\ cur nxt -> nxt ≡ stepFn cur) m0
    (\ cur -> witness (stepFn cur) refl)

stepTrajectoryBaseRefl :
  ∀ (stepFn : Model -> Model) (m0 : Model) ->
  Exists.val (stepTrajectoryDC stepFn m0) zero ≡ m0
stepTrajectoryBaseRefl _ _ = refl

stepTrajectoryStepRefl :
  ∀ (stepFn : Model -> Model) (m0 : Model) (n : Nat) ->
  Exists.val (stepTrajectoryDC stepFn m0) (suc n) ≡
  stepFn (Exists.val (stepTrajectoryDC stepFn m0) n)
stepTrajectoryStepRefl _ _ _ = refl

connectedRolloutDC :
  (h : Hyper) ->
  (x0 x1 eIn eOut r3 tau qIdx actIdx : Int) ->
  (m0 : Model) ->
  Exists (Nat -> Model)
    (\ seqFn -> AffPair (seqFn zero ≡ m0)
      (∀ n -> seqFn (suc n) ≡
        stepModelConnected canonicalLearnerSemantics h
          x0 x1 eIn eOut r3 tau qIdx actIdx (seqFn n)))
connectedRolloutDC h x0 x1 eIn eOut r3 tau qIdx actIdx m0 =
  stepTrajectoryDC
    (stepModelConnected canonicalLearnerSemantics h x0 x1 eIn eOut r3 tau qIdx actIdx)
    m0

@0 connectedRolloutInvariantDC :
  (inv : Model -> Set) ->
  (h : Hyper) ->
  (x0 x1 eIn eOut r3 tau qIdx actIdx : Int) ->
  (m0 : Model) ->
  inv m0 ->
  (∀ m -> inv m -> inv
    (stepModelConnected canonicalLearnerSemantics h
      x0 x1 eIn eOut r3 tau qIdx actIdx m)) ->
  ∀ n -> inv (Exists.val
    (connectedRolloutDC h x0 x1 eIn eOut r3 tau qIdx actIdx m0) n)
connectedRolloutInvariantDC inv h x0 x1 eIn eOut r3 tau qIdx actIdx m0 initOk stepOk n =
  let stepFn = stepModelConnected canonicalLearnerSemantics h x0 x1 eIn eOut r3 tau qIdx actIdx
      dcCert = stepTrajectoryDC stepFn m0
  in inductiveInvariantDC inv stepFn m0 initOk stepOk
       (Exists.val dcCert)
       (AffPair.affFst (Exists.prf dcCert))
       (AffPair.affSnd (Exists.prf dcCert))
       n

