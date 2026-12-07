{-# OPTIONS
--erasure
--rewriting
--confluence-check
--no-eta-equality
--no-projection-like
--no-fast-reduce
--erased-funext
--erased-propext
--erased-quotients
#-}

module FullCoupled.CanonicalLearnerTheorems where

open import FullCoupled.CanonicalLearnerMonolith public
open import Agda.Builtin.Erased.Funext public
open import Agda.Builtin.Erased.Propext public
open import Agda.Builtin.Erased.Quotient public

-- One compile-time certificate covers runtime closure, affine use, rewrites,
-- and the shared SMN/DDC dependencies.
@0 learnerBendCertificate : BendCertificate
learnerBendCertificate = deriveBend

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

@0 quotientLift :
  ∀ {a r b : Level} {A : Set a} {@0 R : A -> A -> Set r} {B : Set b} ->
  (f : A -> B) ->
  (@0 setB : Is-set B) ->
  @0 (∀ {x y} -> R x y -> f x ≡ f y) ->
  A / R -> B
quotientLift f setB respects =
  qrec (λ _ -> _) f
    (λ {x} {y} rel ->
      eqTrans (quotientConstantTransport (resp rel) (f x)) (respects rel))
    (λ _ -> setB)

@0 quotientLiftPoint :
  ∀ {a r b : Level} {A : Set a} {@0 R : A -> A -> Set r} {B : Set b} ->
  (f : A -> B) -> @0 Is-set B ->
  @0 (∀ {x y} -> R x y -> f x ≡ f y) ->
  (x : A) -> quotientLift f _ _ [ x ] ≡ f x
quotientLiftPoint _ _ _ _ = refl

-- Model-specific proof layer. Shared rewriting, postulates, SMN,
-- dependent choice, affine logic, impredicativity, and reflection remain
-- in the learner module. Brouwer continuity principles remain hypotheses
-- of their own domain-specific developments, not global RNN axioms.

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

