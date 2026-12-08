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

-- Relevant identity transport for the constructive bar development.
-- The learner monolith's bendRwt is erased and is therefore unsuitable here.
symBrouwer : ∀ {a : Set} {x y : a} -> x ≡ y -> y ≡ x
symBrouwer refl = refl

substBrouwer :
  ∀ {a : Set} (P : a -> Set) {x y : a} ->
  x ≡ y -> P x -> P y
substBrouwer _ refl px = px

-- Inductive Fan Theorem, with a computed bound equal to bar-tree height.
inductiveFanBound :
  ∀ {U xs} ->
  (bar : InductiveBar U xs) ->
  (α : BrouwerStream) ->
  BoundedBarHit U xs α (inductiveBarHeight bar)
inductiveFanBound (bar-hit member) α =
  mkBoundedBarHit zero zero<successor member
inductiveFanBound (bar-fork {xs = xs} left right) α with α zero in headEq
... | brouwer0 with inductiveFanBound left (tailBrouwerStream α)
...   | mkBoundedBarHit n below member =
        mkBoundedBarHit (suc n)
          (successor<successor (belowMaxBrouwerLeft below))
          (substBrouwer _ (symBrouwer (prefixBrouwerStep {xs = xs} {α = α} {b = brouwer0} headEq)) member)
... | brouwer1 with inductiveFanBound right (tailBrouwerStream α)
...   | mkBoundedBarHit n below member =
        mkBoundedBarHit (suc n)
          (successor<successor (belowMaxBrouwerRight below))
          (substBrouwer _ (symBrouwer (prefixBrouwerStep {xs = xs} {α = α} {b = brouwer1} headEq)) member)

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
brouwerContinuityModulus f bar α = barHitIndex hit , local
  where
    hit : BoundedBarHit (determinesBrouwerPrefix f) [] α
            (inductiveBarHeight bar)
    hit = inductiveFanBound bar α

    local : ∀ β ->
      prefixBrouwer [] α (barHitIndex hit) ≡
      prefixBrouwer [] β (barHitIndex hit) ->
      f α ≡ f β
    local β samePrefix =
      barHitMember hit α β refl (eqSym samePrefix)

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

-- Reflection may use only this closed list of global proof rules.  The
-- actual Agda conversion rules remain the separate REWRITE manifest in the
-- learner monolith.  Candidate applications below are checked by the kernel.
globalReflectedProofWhitelist : List Name
globalReflectedProofWhitelist =
    quote split2Spec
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

