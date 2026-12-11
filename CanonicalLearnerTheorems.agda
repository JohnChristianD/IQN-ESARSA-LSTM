{-# OPTIONS
--type-in-type
--two-level
--rewriting
--confluence-check
--no-eta-equality
--no-projection-like
--no-fast-reduce
--erased-funext
--erased-quotients
--erased-propext
--prop
--no-termination-check
--no-positivity-check
--sized-types
#-}

module CanonicalLearnerTheorems where

open import CanonicalLearnerMonolith public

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

@0 learnerBendCertificate : BendCertificate
learnerBendCertificate = deriveBend
