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

-- Neural-network-specific theorems live in this file. The base theorem
-- monolith remains independent of learner behavior.

-- The fixed-point implementation retains an exact monoid by representing a
-- rolloutAt as a list of one-step maps. Composition is append. Applying the
-- composed list executes each fixed-point step in chronological order.
minLstmStepsAssoc :
  (xs ys zs : List MinLstmStep) ->
  appendMinLstmSteps (appendMinLstmSteps xs ys) zs
    ≡ appendMinLstmSteps xs (appendMinLstmSteps ys zs)
minLstmStepsAssoc [] ys zs = refl
minLstmStepsAssoc (x ∷ xs) ys zs
  rewrite minLstmStepsAssoc xs ys zs = refl

minLstmStepsLeftIdentity :
  (xs : List MinLstmStep) ->
  appendMinLstmSteps [] xs ≡ xs
minLstmStepsLeftIdentity xs = refl

minLstmStepsRightIdentity :
  (xs : List MinLstmStep) ->
  appendMinLstmSteps xs [] ≡ xs
minLstmStepsRightIdentity [] = refl
minLstmStepsRightIdentity (x ∷ xs)
  rewrite minLstmStepsRightIdentity xs = refl

minLstmApplyAppend :
  (xs ys : List MinLstmStep) ->
  (state : Int) ->
  applyMinLstmSteps (appendMinLstmSteps xs ys) state
    ≡ applyMinLstmSteps ys (applyMinLstmSteps xs state)
minLstmApplyAppend [] ys state = refl
minLstmApplyAppend (x ∷ xs) ys state
  rewrite minLstmApplyAppend xs ys (applyMinLstmStep x state) = refl

-- Exact minLSTM coefficient algebra. The parameter S supplies a semiring,
-- so affine composition has its usual associative law without classical
-- axioms or function extensionality. GatePartition encodes f + i = 1.
record Semiring : Set₁ where
  field
    Carrier : Set
    zero# one# : Carrier
    _s⊕_ _s⊗_ : Carrier -> Carrier -> Carrier
    plusAssoc : ∀ x y z -> (x s⊕ y) s⊕ z ≡ x s⊕ (y s⊕ z)
    plusZeroLeft : ∀ x -> zero# s⊕ x ≡ x
    plusZeroRight : ∀ x -> x s⊕ zero# ≡ x
    timesAssoc : ∀ x y z -> (x s⊗ y) s⊗ z ≡ x s⊗ (y s⊗ z)
    timesOneLeft : ∀ x -> one# s⊗ x ≡ x
    timesOneRight : ∀ x -> x s⊗ one# ≡ x
    timesZeroLeft : ∀ x -> zero# s⊗ x ≡ zero#
    timesZeroRight : ∀ x -> x s⊗ zero# ≡ zero#
    distribLeft : ∀ x y z -> x s⊗ (y s⊕ z) ≡ (x s⊗ y) s⊕ (x s⊗ z)

congLocal : ∀ {A B : Set} (f : A -> B) {x y} -> x ≡ y -> f x ≡ f y
congLocal f refl = refl

cong₂Local :
  ∀ {A B C : Set} (f : A -> B -> C) {x x′ y y′} ->
  x ≡ x′ -> y ≡ y′ -> f x y ≡ f x′ y′
cong₂Local f refl refl = refl

symLocal : ∀ {A : Set} {x y : A} -> x ≡ y -> y ≡ x
symLocal refl = refl

transLocal : ∀ {A : Set} {x y z : A} -> x ≡ y -> y ≡ z -> x ≡ z
transLocal refl yz = yz

module MinLstmAffineAlgebra (S : Semiring) where
  open Semiring S public

  record GatePartition : Set where
    constructor mkGatePartition
    field
      forgetGate inputGate : Carrier
      gateMass : forgetGate s⊕ inputGate ≡ one#
  open GatePartition public

  record AffineMap : Set where
    no-eta-equality; pattern
    constructor mkAffineMap
    field
      affineScale affineOffset : Carrier
  open AffineMap public

  identityAffine : AffineMap
  identityAffine = mkAffineMap one# zero#

  _∘ₐ_ : AffineMap -> AffineMap -> AffineMap
  mkAffineMap a₂ b₂ ∘ₐ mkAffineMap a₁ b₁ =
    mkAffineMap (a₂ s⊗ a₁) ((a₂ s⊗ b₁) s⊕ b₂)

  minLstmAffineStep : GatePartition -> Carrier -> AffineMap
  minLstmAffineStep gate candidate =
    mkAffineMap (forgetGate gate) (inputGate gate s⊗ candidate)

  affineComposeAssoc :
    (x y z : AffineMap) ->
    (x ∘ₐ y) ∘ₐ z ≡ x ∘ₐ (y ∘ₐ z)
  affineComposeAssoc (mkAffineMap a₃ b₃)
                    (mkAffineMap a₂ b₂)
                    (mkAffineMap a₁ b₁) =
    cong₂Local mkAffineMap
      (timesAssoc a₃ a₂ a₁)
      (transLocal
        (congLocal (λ v -> v s⊕ b₃)
          (distribLeft a₃ (a₂ s⊗ b₁) b₂))
        (transLocal
          (congLocal (λ v -> (v s⊕ (a₃ s⊗ b₂)) s⊕ b₃)
            (symLocal (timesAssoc a₃ a₂ b₁)))
          (symLocal (plusAssoc ((a₃ s⊗ a₂) s⊗ b₁) (a₃ s⊗ b₂) b₃))))

  affineComposeIdentityLeft :
    (x : AffineMap) -> identityAffine ∘ₐ x ≡ x
  affineComposeIdentityLeft (mkAffineMap a b) =
    cong₂Local mkAffineMap
      (timesOneLeft a)
      (transLocal (congLocal (λ v -> v s⊕ zero#) (timesOneLeft b))
                  (plusZeroRight b))

  affineComposeIdentityRight :
    (x : AffineMap) -> x ∘ₐ identityAffine ≡ x
  affineComposeIdentityRight (mkAffineMap a b) =
    cong₂Local mkAffineMap
      (timesOneRight a)
      (transLocal (congLocal (λ v -> v s⊕ b) (timesZeroRight a))
                  (plusZeroLeft b))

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
    rolloutAt = Exists.val rollout
    stepWitness = AffPair.affSnd (Exists.prf rollout)

    go : (n : Nat) -> inv n (rolloutAt n)
    go zero = initOk
    go (suc n) with stepWitness n
    ... | refl = stepOk n (rolloutAt n) (go n)

