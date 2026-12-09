{-# OPTIONS
--rewriting
--confluence-check
--no-eta-equality
--no-projection-like
--no-fast-reduce
--erased-quotients
#-}

module CanonicalLearnerTheorems where

-- Only neural-network-specific consequences belong in this module.
open import CanonicalLearnerMonolith public

@0 learnerFunExt :
  (f g : Model -> Int) -> (∀ m -> f m ≡ g m) -> f ≡ g
learnerFunExt f g pointwise = funext pointwise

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

