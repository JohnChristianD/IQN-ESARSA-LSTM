{-# OPTIONS
--erasure
--rewriting
--confluence-check
--no-eta-equality
--no-projection-like
--no-fast-reduce
--erased-quotients
#-}

module FullCoupled.CanonicalLearnerTheorems where

open import FullCoupled.CanonicalLearnerMonolith public
open import Agda.Builtin.Erased.Quotient public

-- Model-specific proof layer. Shared rewriting, postulates, SMN,
-- dependent choice, affine logic, impredicativity, and reflection remain
-- in the learner module. No Brouwer uniform-continuity principle is assumed:
-- it is a separate compact-domain theorem, not an affine resource rule.

@0 runtimeRootIsWhitelisted :
  nameMember (quote stepModelConnected) learnerRuntimeWhitelist ≡ True
runtimeRootIsWhitelisted = refl

@0 constructorOwnerIsNotADependency :
  removeName (quote Model) (quote Model ∷ quote ParamState ∷ []) ≡
    (quote ParamState ∷ [])
constructorOwnerIsNotADependency = refl

@0 stepModelConnectedAffProof : Exists (List Occur) (\ us -> ctxFromOccs us ⊢ :- (○ tensorOfOccs us))
stepModelConnectedAffProof = checkRuntimeFn stepModelConnected

@0 initModelAffProof : Exists (List Occur) (\ us -> ctxFromOccs us ⊢ :- (○ tensorOfOccs us))
initModelAffProof = checkRuntimeFn initModel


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

@0 connectedTailStableDC :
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
connectedTailStableDC inv h x0 x1 eIn eOut r3 tau qIdx actIdx m0 initOk stepOk n =
  let stepFn = stepModelConnected canonicalLearnerSemantics h x0 x1 eIn eOut r3 tau qIdx actIdx
      dcCert = stepTrajectoryDC stepFn m0
  in inductiveInvariantDC inv stepFn m0 initOk stepOk
       (Exists.val dcCert)
       (AffPair.affFst (Exists.prf dcCert))
       (AffPair.affSnd (Exists.prf dcCert))
       n

