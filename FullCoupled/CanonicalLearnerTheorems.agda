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

-- Quotient support is proof-layer only; RNN runtime remains quotient-free.
-- These are the actual builtin quotient laws: relation-respect and set
-- truncation. They do not assert that arbitrary quotient equality reflects R.
@0 quotientRelationRespects :
  ∀ {a r} {A : Set a} {@0 R : A -> A -> Set r} {x y : A} ->
    R x y -> [ x ] ≡ [ y ]
quotientRelationRespects = resp

@0 quotientSetTruncation :
  ∀ {a r} {A : Set a} {@0 R : A -> A -> Set r} ->
    Is-set (A / R)
quotientSetTruncation = set

quotientRec :
  ∀ {a r p} {A : Set a} {@0 R : A -> A -> Set r} ->
  (P : A / R -> Set p) ->
  (f : ∀ x -> P [ x ]) ->
  @0 (∀ {x y} (rel : R x y) ->
      subst P (resp rel) (f x) ≡ f y) ->
  @0 (∀ x -> Is-set (P x)) ->
  (q : A / R) -> P q
quotientRec = qrec

-- No weak-Brouwer principle is postulated: its exact statement belongs in
-- a separate theorem with explicit hypotheses, not in the runtime kernel.

-- Model-specific proof layer. Shared rewriting, SMN, dependent recursion,
-- affine logic, impredicativity, and reflection remain in the learner module.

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
@0 splitDataAffProof : Exists (List Occur) (\ us -> ctxFromOccs us ⊢ :- (○ tensorOfOccs us))
splitDataAffProof = checkRuntimeFn splitData

connectedTailStableDC inv h x0 x1 eIn eOut r3 tau qIdx actIdx m0 initOk stepOk n =
  let stepFn = stepModelConnected canonicalLearnerSemantics h x0 x1 eIn eOut r3 tau qIdx actIdx
      dcCert = stepTrajectoryDC stepFn m0
  in inductiveInvariantDC inv stepFn m0 initOk stepOk
       (Exists.val dcCert)
       (AffPair.affFst (Exists.prf dcCert))
       (AffPair.affSnd (Exists.prf dcCert))
       n

