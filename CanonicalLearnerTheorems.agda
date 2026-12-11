{-# OPTIONS
--rewriting
--confluence-check
--no-eta-equality
--no-projection-like
--no-fast-reduce
--erased-funext
--erased-quotients
#-}

module CanonicalLearnerTheorems where

open import CanonicalLearnerMonolith public

-- Exact monoid: lists of concrete Double-valued MinGRU state endomorphisms.
-- Composition is represented by append; associativity and units are
-- structural, independent of the floating-point implementation of each scalar endomorphism.

minGruStepsAssoc :
  (xs ys zs : List MinGruStep) ->
  appendMinGruSteps (appendMinGruSteps xs ys) zs
    ≡ appendMinGruSteps xs (appendMinGruSteps ys zs)
minGruStepsAssoc [] ys zs = refl
minGruStepsAssoc (x ∷ xs) ys zs
  rewrite minGruStepsAssoc xs ys zs = refl

minGruStepsLeftIdentity :
  (xs : List MinGruStep) ->
  appendMinGruSteps [] xs ≡ xs
minGruStepsLeftIdentity xs = refl

minGruStepsRightIdentity :
  (xs : List MinGruStep) ->
  appendMinGruSteps xs [] ≡ xs
minGruStepsRightIdentity [] = refl
minGruStepsRightIdentity (x ∷ xs)
  rewrite minGruStepsRightIdentity xs = refl

minGruApplyAppend :
  (xs ys : List MinGruStep) ->
  (state : Double) ->
  minGruApplySteps (appendMinGruSteps xs ys) state
    ≡ minGruApplySteps ys (minGruApplySteps xs state)
minGruApplyAppend [] ys state = refl
minGruApplyAppend (x ∷ xs) ys state
  rewrite minGruApplyAppend xs ys (minGruApplyStep x state) = refl

minGruIdentityAction :
  (state : Double) -> minGruApplySteps [] state ≡ state
minGruIdentityAction state = refl

-- One transition has the exact Puffer minGRU state-map form
-- h' = h + z * (candidate - h). The highway output is an output map;
-- it does not alter the recurrent state endomorphism.

minGruStepEndomorphism :
  (step : MinGruStep) -> Double -> Double
minGruStepEndomorphism = minGruApplyStep

minGruStepIsEndomorphism :
  (step : MinGruStep) -> (state : Double) ->
  minGruStepEndomorphism step state ≡ minGruApplyStep step state
minGruStepIsEndomorphism step state = refl

-- Dependent-choice certificate for any fixed learner transition.
stepTrajectoryDC :
  (stepFn : Model -> Model) ->
  (m0 : Model) ->
  Exists (Nat -> Model)
    (\ rolloutAt -> AffPair (rolloutAt zero ≡ m0)
      (∀ n -> rolloutAt (suc n) ≡ stepFn (rolloutAt n)))
stepTrajectoryDC stepFn m0 =
  ddcNat
    (\ _ current next -> next ≡ stepFn current)
    m0
    (\ _ current -> witness (stepFn current) refl)

-- Fixed-counter stream. Reusing key and coordinates gives common random
-- numbers at every compared policy transition.
connectedRolloutDC :
  (h : Hyper) ->
  (key0 key1 : Int) (episode stepIndex noiseSite : Nat) ->
  (x0 x1 reward : Double) ->
  (terminal anti : Bool) ->
  (m0 : Model) ->
  Exists (Nat -> Model)
    (\ rolloutAt -> AffPair (rolloutAt zero ≡ m0)
      (∀ n -> rolloutAt (suc n) ≡
        stepModelConnected canonicalLearnerSemantics h
          key0 key1 episode stepIndex noiseSite
          x0 x1 reward terminal anti (rolloutAt n)))
connectedRolloutDC h key0 key1 episode stepIndex noiseSite
  x0 x1 reward terminal anti m0 =
  stepTrajectoryDC
    (stepModelConnected canonicalLearnerSemantics h
      key0 key1 episode stepIndex noiseSite
      x0 x1 reward terminal anti)
    m0

-- Time-indexed counter stream and time-indexed rewards/termination.
-- This is the constructive dependent sequence used for CRN rollouts.
connectedRolloutCRNDC :
  (h : Hyper) ->
  (key0 key1 : Int) (episode noiseSite : Nat) ->
  (counterAt : Nat -> Nat) ->
  (x0 x1 : Double) ->
  (rewardAt : Nat -> Double) ->
  (terminalAt : Nat -> Bool) ->
  (anti : Bool) ->
  (m0 : Model) ->
  Exists (Nat -> Model)
    (\ rolloutAt -> AffPair (rolloutAt zero ≡ m0)
      (∀ n -> rolloutAt (suc n) ≡
        stepModelConnectedCRN canonicalLearnerSemantics h
          key0 key1 episode (counterAt n) noiseSite
          x0 x1 (rewardAt n) (terminalAt n) anti (rolloutAt n)))
connectedRolloutCRNDC h key0 key1 episode noiseSite
  counterAt x0 x1 rewardAt terminalAt anti m0 =
  ddcNat
    (\ n current next ->
      next ≡ stepModelConnectedCRN canonicalLearnerSemantics h
        key0 key1 episode (counterAt n) noiseSite
        x0 x1 (rewardAt n) (terminalAt n) anti current)
    m0
    (\ n current ->
      witness
        (stepModelConnectedCRN canonicalLearnerSemantics h
          key0 key1 episode (counterAt n) noiseSite
          x0 x1 (rewardAt n) (terminalAt n) anti current)
        refl)

@0 connectedRolloutInvariantDC :
  (inv : Model -> Set) ->
  (h : Hyper) ->
  (key0 key1 : Int) (episode stepIndex noiseSite : Nat) ->
  (x0 x1 reward : Double) ->
  (terminal anti : Bool) ->
  (m0 : Model) ->
  inv m0 ->
  (∀ m -> inv m ->
    inv (stepModelConnected canonicalLearnerSemantics h
      key0 key1 episode stepIndex noiseSite
      x0 x1 reward terminal anti m)) ->
  ∀ n -> inv
    (Exists.val
      (connectedRolloutDC h key0 key1 episode stepIndex noiseSite
        x0 x1 reward terminal anti m0) n)
connectedRolloutInvariantDC inv h key0 key1 episode stepIndex noiseSite
  x0 x1 reward terminal anti m0 initOk stepOk n =
  let stepFn = stepModelConnected canonicalLearnerSemantics h
        key0 key1 episode stepIndex noiseSite
        x0 x1 reward terminal anti
      dcCert = stepTrajectoryDC stepFn m0
  in inductiveInvariantDC inv stepFn m0 initOk stepOk
       (Exists.val dcCert)
       (AffPair.affFst (Exists.prf dcCert))
       (AffPair.affSnd (Exists.prf dcCert))
       n

@0 connectedRolloutCRNInvariantDC :
  (inv : Nat -> Model -> Set) ->
  (h : Hyper) ->
  (key0 key1 : Int) (episode noiseSite : Nat) ->
  (counterAt : Nat -> Nat) ->
  (x0 x1 : Double) ->
  (rewardAt : Nat -> Double) ->
  (terminalAt : Nat -> Bool) ->
  (anti : Bool) ->
  (m0 : Model) ->
  inv zero m0 ->
  (∀ n m -> inv n m ->
    inv (suc n)
      (stepModelConnectedCRN canonicalLearnerSemantics h
        key0 key1 episode (counterAt n) noiseSite
        x0 x1 (rewardAt n) (terminalAt n) anti m)) ->
  ∀ n -> inv n
    (Exists.val
      (connectedRolloutCRNDC h key0 key1 episode noiseSite counterAt
        x0 x1 rewardAt terminalAt anti m0) n)
connectedRolloutCRNInvariantDC inv h key0 key1 episode noiseSite
  counterAt x0 x1 rewardAt terminalAt anti m0 initOk stepOk =
  go zero
  where
    rollout = connectedRolloutCRNDC h key0 key1 episode noiseSite
      counterAt x0 x1 rewardAt terminalAt anti m0
    rolloutAt = Exists.val rollout
    stepWitness = AffPair.affSnd (Exists.prf rollout)

    go : (n : Nat) -> inv n (rolloutAt n)
    go zero = initOk
    go (suc n) with stepWitness n
    ... | refl = stepOk n (rolloutAt n) (go n)

-- The Kelly increment log(1 + f*R) is unbounded below as
-- gross wealth approaches zero. The unbounded logarithmic return near bankruptcy does not bound
-- the corresponding real-valued increments or prove a martingale CLT.
-- These fields name proposition types; they do not carry evidence. A CLT
-- still requires predictable quadratic-variation convergence, conditional
-- Lindeberg, and explicit step-scale control.

record KellyMartingaleConditions (increments : Nat -> Double) : Set₁ where
  field
    conditionalVarianceConverges : Set
    conditionalLindebergHolds : Set
    stepScaleBounded : Set

@0 learnerBendCertificate : BendCertificate
learnerBendCertificate = deriveBend
