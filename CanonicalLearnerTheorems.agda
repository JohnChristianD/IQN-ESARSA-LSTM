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

-- Neural-network-specific behavior theorems only. General dependent choice,
-- quotient lifting, and reflected rewriting live in the base module.
-- Brouwer continuity remains domain-specific input, never a global learner axiom.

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
  ddcNat
    (\ _ cur nxt -> nxt ≡ stepFn cur)
    m0
    (\ _ cur -> witness (stepFn cur) refl)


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

-- Counter-addressed rollout: counterAt n chooses the Philox step lane.
-- Reusing key and coordinates across compared learners gives common random
-- numbers; changing anti from False to True flips one centered noise lane.
connectedRolloutCRNDC :
  (h : Hyper) ->
  (key0 key1 episode noiseSite blockIndex : Int) ->
  (anti : Bool) ->
  (counterAt : Nat -> Int) ->
  (x0 x1 r3 tau qIdx actIdx : Int) ->
  (m0 : Model) ->
  Exists (Nat -> Model)
    (\ seqFn -> AffPair (seqFn zero ≡ m0)
      (∀ n -> seqFn (suc n) ≡
        stepModelConnectedCRN canonicalLearnerSemantics h
          key0 key1 episode (counterAt n) noiseSite blockIndex anti
          x0 x1 r3 tau qIdx actIdx (seqFn n)))
connectedRolloutCRNDC h key0 key1 episode noiseSite blockIndex anti counterAt
  x0 x1 r3 tau qIdx actIdx m0 =
  ddcNat
    (\ n prev next ->
      next ≡ stepModelConnectedCRN canonicalLearnerSemantics h
        key0 key1 episode (counterAt n) noiseSite blockIndex anti
        x0 x1 r3 tau qIdx actIdx prev)
    m0
    (\ n prev ->
      witness
        (stepModelConnectedCRN canonicalLearnerSemantics h
          key0 key1 episode (counterAt n) noiseSite blockIndex anti
          x0 x1 r3 tau qIdx actIdx prev)
        refl)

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

-- Constructive invariant induction for a counter-indexed CRN stream.
-- The transition varies with n, so this proof uses the actual DDC witness
-- for each successor rather than pretending the CRN step is stationary.
@0 connectedRolloutCRNInvariantDC :
  (inv : Nat -> Model -> Set) ->
  (h : Hyper) ->
  (key0 key1 episode noiseSite blockIndex : Int) ->
  (anti : Bool) ->
  (counterAt : Nat -> Int) ->
  (x0 x1 r3 tau qIdx actIdx : Int) ->
  (m0 : Model) ->
  inv zero m0 ->
  (∀ n m -> inv n m ->
    inv (suc n)
      (stepModelConnectedCRN canonicalLearnerSemantics h
        key0 key1 episode (counterAt n) noiseSite blockIndex anti
        x0 x1 r3 tau qIdx actIdx m)) ->
  ∀ n -> inv n
    (Exists.val
      (connectedRolloutCRNDC h key0 key1 episode noiseSite blockIndex anti
        counterAt x0 x1 r3 tau qIdx actIdx m0) n)
connectedRolloutCRNInvariantDC inv h key0 key1 episode noiseSite blockIndex anti
  counterAt x0 x1 r3 tau qIdx actIdx m0 initOk stepOk =
  go zero
  where
    rollout = connectedRolloutCRNDC h key0 key1 episode noiseSite blockIndex anti
      counterAt x0 x1 r3 tau qIdx actIdx m0
    sequence = Exists.val rollout
    stepWitness = AffPair.affSnd (Exists.prf rollout)

    go : (n : Nat) -> inv n (sequence n)
    go zero = initOk
    go (suc n) with stepWitness n
    ... | refl = stepOk n (sequence n) (go n)

