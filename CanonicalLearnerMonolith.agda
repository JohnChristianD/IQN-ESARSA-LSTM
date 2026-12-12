{-# OPTIONS
--rewriting
--confluence-check
--no-eta-equality
--erased-funext
--erased-quotients
--erased-propext
--prop
#-}

module CanonicalLearnerMonolith where

open import Agda.Primitive using (Level ; lzero ; lsuc ; _⊔_ ; Prop) public
open import Agda.Builtin.Equality.Rewrite public
open import Agda.Builtin.Sigma public using (Σ) renaming (_,_ to _Σ,_)
open import Agda.Builtin.String public using () renaming (String to ReflString)
-- These imports provide erased function extensionality and set quotients.
open import Agda.Builtin.Erased.Funext public
open import Agda.Builtin.Erased.Quotient public
open import Agda.Builtin.Erased.Propext public using (propext)
open import Haskell.Prelude public renaming (_/_ to _÷_)
-- Keep the runtime-relevant reflection surface explicit and collision-free.
-- The local audit opens the complete API only inside its compile-time module.
open import Agda.Builtin.Reflection public
  using
    ( Name; primQNameEquality; primShowQName
    ; visible; hidden; instance′
    ; relevant
    ; ArgInfo; arg-info; Arg; arg
    ; modality; Quantity; quantity-0; quantity-ω
    ; Term; var; con; def; lam; pat-lam; lit; meta; unknown; agda-sort
    ; Clause; clause; absurd-clause
    ; Definition; function; data-type; record-type; data-cons; axiom; prim-fun
    ; strErr
    ; TC; bindTC; returnTC; unify; typeError; quoteTC; getDefinition; getType
    )
  renaming (Type to ReflType; abs to reflAbs; pi to reflPi)
import Agda.Builtin.Reflection as Refl

-- ============================================================================
-- SECTION I. METATHEORY + METAPROGRAMMING (FOUNDATIONS)
-- ============================================================================
natLeBool : Nat -> Nat -> Bool
natLeBool m n = m <= n

-- Enumerate a bounded natural range through the Prelude Enum instance.
natTokens : Nat -> List Nat
natTokens n = enumFromTo 1 n

dropFour : List Nat -> List Nat
dropFour (_ ∷ _ ∷ _ ∷ _ ∷ rest) = rest
dropFour _ = []

dropNine : List Nat -> List Nat
dropNine (_ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ rest) = rest
dropNine _ = []

ensureNonEmpty : List Nat -> List Nat
ensureNonEmpty [] = zero ∷ []
ensureNonEmpty tokens = tokens

{-# COMPILE AGDA2HS natTokens #-}

{-# COMPILE AGDA2HS natLeBool #-}

-- Explicit duplicators for the scalar types admitted by the affine
-- runtime. Their semantics are defined here, once, and extracted directly.
dupInt : Int -> (Int × Int)
dupInt x = x , x

dupInteger : Integer -> (Integer × Integer)
dupInteger x = x , x

dupNat : Nat -> (Nat × Nat)
dupNat x = x , x

dupBool : Bool -> (Bool × Bool)
dupBool x = x , x

@0 dupIntSpec : ∀ x -> dupInt x ≡ (x , x)
dupIntSpec x = refl

@0 dupIntegerSpec : ∀ x -> dupInteger x ≡ (x , x)
dupIntegerSpec x = refl

@0 dupNatSpec : ∀ x -> dupNat x ≡ (x , x)
dupNatSpec x = refl

@0 dupBoolSpec : ∀ x -> dupBool x ≡ (x , x)
dupBoolSpec x = refl

{-# COMPILE AGDA2HS dupInt #-}
{-# COMPILE AGDA2HS dupInteger #-}
{-# COMPILE AGDA2HS dupNat #-}
{-# COMPILE AGDA2HS dupBool #-}

-- Reuse Haskell.Prelude's Fractional and Floating instances for Double.
hsDivDouble : Double -> Double -> Double
hsDivDouble x y = x ÷ y

hsExpDouble : Double -> Double
hsExpDouble = exp

hsLogDouble : Double -> Double
hsLogDouble = log

hsSqrtDouble : Double -> Double
hsSqrtDouble = sqrt

{-# COMPILE AGDA2HS hsDivDouble #-}
{-# COMPILE AGDA2HS hsExpDouble #-}
{-# COMPILE AGDA2HS hsLogDouble #-}
{-# COMPILE AGDA2HS hsSqrtDouble #-}



record AffPair (a b : Set) : Set where
  no-eta-equality; pattern
  constructor MkAffPair
  field
    affFst : a
    affSnd : b

open AffPair public

withAffPair : ∀ {a b c : Set} -> AffPair a b -> (a -> b -> c) -> c
withAffPair (MkAffPair x y) k = k x y

{-# COMPILE AGDA2HS AffPair #-}
{-# COMPILE AGDA2HS withAffPair #-}

-- ============================================================================
-- SECTION I. METATHEORY CORE (SMN + DEPENDENT CHOICE)
-- ============================================================================

module Metatheory where

  @0 eqSym : ∀ {a : Set} {x y : a} -> x ≡ y -> y ≡ x
  eqSym refl = refl

  @0 eqTrans : ∀ {a : Set} {x y z : a} -> x ≡ y -> y ≡ z -> x ≡ z
  eqTrans refl q = q

  @0 eqCong : ∀ {a b : Set} (f : a -> b) {x y : a} -> x ≡ y -> f x ≡ f y
  eqCong _ refl = refl

  -- BendTT's Rwt: the sole proof-directed equality transport.
  -- Its refl computation is definitional; it is not a global rewrite rule.
  @0 bendRwt :
    ∀ {a : Set} (P : a -> Set) {x y : a} ->
      x ≡ y -> P x -> P y
  bendRwt _ refl px = px

  data Depth : Set where
    dZero : Depth
    dSuc  : Depth -> Depth

  @0 dN : Nat -> Depth
  dN zero    = dZero
  dN (suc n) = dSuc (dN n)

  data Ty : Set where
    tInt  : Ty
    tVar  : Depth -> Ty
    tArr  : Ty -> Ty -> Ty
    tProd : Ty -> Ty -> Ty
    tAll  : Ty -> Ty

  data Env : Set where
    nil  : Env
    cons : Ty -> Env -> Env

  lookupTy : Depth -> Env -> Ty
  lookupTy _        nil          = tInt
  lookupTy dZero    (cons h _)   = h
  lookupTy (dSuc n) (cons _ rst) = lookupTy n rst

  El : Depth -> Env -> Ty -> Set
  El dZero     e c           = Int
  El (dSuc d)  e tInt        = Int
  El (dSuc d)  e (tArr a b)  = El d e a -> El d e b
  El (dSuc d)  e (tProd a b) = AffPair (El d e a) (El d e b)
  El (dSuc d)  e (tVar i)    = El d e (lookupTy i e)
  El (dSuc d)  e (tAll body) = (a : Ty) -> El d (cons a e) body

  -- Definitional computation lemmas; no postulated rewrite equations.
  @0 elZero : ∀ e c -> El dZero e c ≡ Int
  elZero e c = refl

  @0 elInt : ∀ d e -> El (dSuc d) e tInt ≡ Int
  elInt d e = refl

  @0 elArr : ∀ d e a b -> El (dSuc d) e (tArr a b) ≡ (El d e a -> El d e b)
  elArr d e a b = refl

  @0 elProd : ∀ d e a b -> El (dSuc d) e (tProd a b) ≡ AffPair (El d e a) (El d e b)
  elProd d e a b = refl

  @0 elVar : ∀ d e i -> El (dSuc d) e (tVar i) ≡ El d e (lookupTy i e)
  elVar d e i = refl

  @0 elAll : ∀ d e body -> El (dSuc d) e (tAll body) ≡ ((a : Ty) -> El d (cons a e) body)
  elAll d e body = refl

  data Bot : Set where

  Not : Set -> Set
  Not p = p -> Bot

  record Exists (dom : Set) (pred : dom -> Set) : Set where
    no-eta-equality
    constructor witness
    field
      val : dom
      prf : pred val

  data LeNat : Nat -> Nat -> Set where
    zLe : ∀ {n} -> LeNat zero n
    sLe : ∀ {m n} -> LeNat m n -> LeNat (suc m) (suc n)

  data StepRes : Set where
    halt    : Nat -> StepRes
    pending : StepRes

  postulate
    _↦_ : {i j : Level}{A : Set i}{B : Set j} → A → B → Set (i ⊔ j)

  {-# BUILTIN REWRITE _↦_ #-}


  postulate
    qStep : Nat -> Nat -> Nat -> StepRes
    qSmn  : Nat -> Nat -> Nat
    qPair : Nat -> Nat -> Nat

  RunsTo : Nat -> Nat -> Nat -> Set
  RunsTo e x v = Exists Nat (\ fuel -> qStep e x fuel ≡ halt v)

  postulate
    @0 qStepStationary :
      ∀ e x fuel₁ fuel₂ v ->
      LeNat fuel₁ fuel₂ ->
      qStep e x fuel₁ ≡ halt v ->
      qStep e x fuel₂ ≡ halt v

    qStepZero    : ∀ e x -> qStep e x zero ↦ pending
    qStepSmnRule : ∀ e idx x fuel -> qStep (qSmn e idx) x (suc fuel) ↦ qStep e (qPair idx x) fuel

  {-# REWRITE qStepZero qStepSmnRule #-}

  pending≢halt : ∀ {v} -> pending ≡ halt v -> Bot
  pending≢halt ()

  botElim : ∀ {@0 a : Set} -> Bot -> a
  botElim ()

  qStepSmn :
    ∀ e idx x v ->
    AffPair
      (RunsTo (qSmn e idx) x v ->
       RunsTo e (qPair idx x) v)
      (RunsTo e (qPair idx x) v ->
       RunsTo (qSmn e idx) x v)
  qStepSmn e idx x v = MkAffPair fwd bwd
    where
      fwd : RunsTo (qSmn e idx) x v -> RunsTo e (qPair idx x) v
      fwd p with Exists.val p | Exists.prf p
      ... | zero  | eq = botElim (pending≢halt eq)
      ... | suc k | eq = witness k eq

      bwd : RunsTo e (qPair idx x) v -> RunsTo (qSmn e idx) x v
      bwd p = witness (suc (Exists.val p)) (Exists.prf p)

  record CanonicalLearnerSemantics : Set where
    no-eta-equality
    constructor mkCanonicalLearnerSemantics
    field
      @0 semanticsStationary :
        ∀ e x fuel₁ fuel₂ v ->
        LeNat fuel₁ fuel₂ ->
        qStep e x fuel₁ ≡ halt v ->
        qStep e x fuel₂ ≡ halt v
      semanticsSMN :
        ∀ e idx x v ->
        AffPair
          (RunsTo (qSmn e idx) x v ->
           RunsTo e (qPair idx x) v)
          (RunsTo e (qPair idx x) v ->
           RunsTo (qSmn e idx) x v)

  bellmanSelectAff : Nat -> (Nat -> Int) -> Nat
  bellmanSelectAff zero    _ = zero
  bellmanSelectAff (suc h) f =
    let bestRest = bellmanSelectAff h f
    in if f bestRest < f (suc h) then suc h else bestRest

  data Polarity : Set where
    pos : Polarity
    neg : Polarity

  infixr 7 _⊗_ _⊕_ _&_ _⅋_
  infix  8 ↑_ ↓_ ¬⁺_ ¬⁻_

  data 𝕋 : Polarity -> Set where
    _⊗_       : 𝕋 pos -> 𝕋 pos -> 𝕋 pos
    _⊕_       : 𝕋 pos -> 𝕋 pos -> 𝕋 pos
    _&_       : 𝕋 neg -> 𝕋 neg -> 𝕋 neg
    _⅋_       : 𝕋 neg -> 𝕋 neg -> 𝕋 neg
    𝟙         : 𝕋 pos
    𝟘         : 𝕋 pos
    linTop    : 𝕋 neg
    linBottom : 𝕋 neg
    ↑_        : 𝕋 pos -> 𝕋 neg
    ↓_        : 𝕋 neg -> 𝕋 pos
    ¬⁺_       : 𝕋 pos -> 𝕋 pos
    ¬⁻_       : 𝕋 neg -> 𝕋 neg

  infix 9 ○_ ●_

  data T : Set where
    ○_ : ∀ {p} -> 𝕋 p -> T
    ●_ : ∀ {p} -> 𝕋 p -> T

  infix 5 :-_

  data J : Set where
    :-_ : T -> J
    #   : J

  data Occur : Set where
    ■ : Occur
    □ : Occur

  data SplitOcc : Occur -> Occur -> Occur -> Set where
    spLR : SplitOcc ■ □ ■
    spRL : SplitOcc □ ■ ■
    sp00 : SplitOcc □ □ □

  infixl 6 _∷ᶜ_

  data Ctx : Set where
    ε    : Ctx
    _∷ᶜ_ : Ctx -> (T × Occur) -> Ctx

  allZero : Ctx -> Ctx
  allZero ε              = ε
  allZero (g ∷ᶜ (t , _)) = allZero g ∷ᶜ (t , □)

  data _∋_ : Ctx -> T -> Set where
    zVar : ∀ {g t u} -> (g ∷ᶜ (t , u)) ∋ t
    sVar : ∀ {g t x u} -> g ∋ t -> (g ∷ᶜ (x , u)) ∋ t

  markVar : ∀ {g t} -> g ∋ t -> Ctx
  markVar (zVar {g} {t})    = allZero g ∷ᶜ (t , ■)
  markVar (sVar {x = x} ix) = markVar ix ∷ᶜ (x , □)

  data _⊎_≅_ : Ctx -> Ctx -> Ctx -> Set where
    spNil  : ε ⊎ ε ≅ ε
    spCons : ∀ {g1 g2 g3 t u1 u2 u3} -> g1 ⊎ g2 ≅ g3 -> SplitOcc u1 u2 u3 ->
             (g1 ∷ᶜ (t , u1)) ⊎ (g2 ∷ᶜ (t , u2)) ≅ (g3 ∷ᶜ (t , u3))

  infix 4 _⊢_

  data _⊢_ : Ctx -> J -> Set where
    var        : ∀ {g t} (ix : g ∋ t) -> markVar ix ⊢ :- t
    _·_        : ∀ {g1 g2 g3 p} {a : 𝕋 p} -> g1 ⊢ :- (● a) -> g2 ⊢ :- (○ a) -> g1 ⊎ g2 ≅ g3 -> g3 ⊢ #
    affineDrop : ∀ {g j t} -> g ⊢ j -> (g ∷ᶜ (t , □)) ⊢ j
    ⊢𝟙         : ε ⊢ :- (○ 𝟙)
    ⊢linTop    : ∀ {g} -> g ⊢ :- (● linTop)
    ⊢⊗         : ∀ {g1 g2 g3} {a b : 𝕋 pos} -> g1 ⊢ :- (○ a) -> g2 ⊢ :- (○ b) -> g1 ⊎ g2 ≅ g3 -> g3 ⊢ :- (○ (a ⊗ b))
    ⊢⊕₁        : ∀ {g} {a b : 𝕋 pos} -> g ⊢ :- (○ a) -> g ⊢ :- (○ (a ⊕ b))
    ⊢⊕₂        : ∀ {g} {a b : 𝕋 pos} -> g ⊢ :- (○ b) -> g ⊢ :- (○ (a ⊕ b))
    ⊢&         : ∀ {g} {a b : 𝕋 neg} -> g ⊢ :- (● a) -> g ⊢ :- (● b) -> g ⊢ :- (● (a & b))
    ⊢⅋         : ∀ {g} {a b : 𝕋 neg} -> ((g ∷ᶜ (○ (↓ a) , ■)) ∷ᶜ (○ (↓ b) , ■)) ⊢ # -> g ⊢ :- (● (a ⅋ b))
    ⊢↑         : ∀ {g} {a : 𝕋 pos} -> (g ∷ᶜ (○ a , ■)) ⊢ # -> g ⊢ :- (○ (↑ a))
    ⊢↓         : ∀ {g} {a : 𝕋 neg} -> (g ∷ᶜ (● a , ■)) ⊢ # -> g ⊢ :- (● (↓ a))

  splitZeroL : (g : Ctx) -> allZero g ⊎ g ≅ g
  splitZeroL ε              = spNil
  splitZeroL (g ∷ᶜ (_ , □)) = spCons (splitZeroL g) sp00
  splitZeroL (g ∷ᶜ (_ , ■)) = spCons (splitZeroL g) spRL

  ctxFromOccs : List Occur -> Ctx
  ctxFromOccs []       = ε
  ctxFromOccs (u ∷ us) = ctxFromOccs us ∷ᶜ (○ 𝟙 , u)

  tensorOfOccs : List Occur -> 𝕋 pos
  tensorOfOccs []       = 𝟙
  tensorOfOccs (□ ∷ us) = tensorOfOccs us
  tensorOfOccs (■ ∷ us) = 𝟙 ⊗ tensorOfOccs us

  synthTensorProof : (us : List Occur) -> ctxFromOccs us ⊢ :- (○ tensorOfOccs us)
  synthTensorProof []       = ⊢𝟙
  synthTensorProof (□ ∷ us) = affineDrop (synthTensorProof us)
  synthTensorProof (■ ∷ us) =
    ⊢⊗ (var (zVar {g = ctxFromOccs us} {t = ○ 𝟙} {u = ■}))
       (affineDrop (synthTensorProof us))
       (spCons (splitZeroL (ctxFromOccs us)) spLR)

  mkAffCert : (us : List Occur) -> Exists (List Occur) (\ vs -> ctxFromOccs vs ⊢ :- (○ tensorOfOccs vs))
  mkAffCert us = witness us (synthTensorProof us)

  mutual
    interpPos : 𝕋 pos -> Ty
    interpPos (a ⊗ b) = tProd (interpPos a) (interpPos b)
    interpPos (a ⊕ b) = tProd tInt (tProd (interpPos a) (interpPos b))
    interpPos 𝟙       = tInt
    interpPos 𝟘       = tInt
    interpPos (↓ a)   = interpNeg a
    interpPos (¬⁺ a)  = tArr (interpPos a) tInt

    interpNeg : 𝕋 neg -> Ty
    interpNeg (a & b)   = tProd (interpNeg a) (interpNeg b)
    interpNeg (a ⅋ b)   = tArr (interpNeg a) (interpNeg b)
    interpNeg linTop    = tInt
    interpNeg linBottom = tInt
    interpNeg (↑ a)     = tArr (interpPos a) tInt
    interpNeg (¬⁻ a)    = tArr (interpNeg a) tInt

  interpTy : ∀ {p} -> 𝕋 p -> Ty
  interpTy {pos} a = interpPos a
  interpTy {neg} a = interpNeg a

  interpT : T -> Ty
  interpT (○ a) = interpTy a
  interpT (● a) = interpTy a

  @0 tensorN : Nat -> 𝕋 pos
  tensorN zero    = 𝟙
  tensorN (suc n) = 𝟙 ⊗ tensorN n

  @0 modelLinTy : 𝕋 pos
  modelLinTy = tensorN 17

  @0 modelElTy : Ty
  modelElTy = interpPos modelLinTy

  @0 stepElCode : Ty
  stepElCode = tAll (tArr (tArr (tVar dZero) (tVar dZero)) (tArr modelElTy modelElTy))

  @0 optCtx : Ctx
  @0 optCtx = (ε ∷ᶜ (○ (↓ (↑ 𝟙)) , ■)) ∷ᶜ (● (↑ 𝟙) , □)

  @0 optIx : optCtx ∋ (○ (↓ (↑ 𝟙)))
  @0 optIx = sVar (zVar {g = ε} {t = ○ (↓ (↑ 𝟙))} {u = ■})

  @0 optCert : optCtx ⊢ :- (○ (↓ (↑ 𝟙)))
  optCert = var optIx

open Metatheory public

-- Pédrot's CT∃ is proposition-valued, not computational Sigma data.
-- --prop gives definitional proof irrelevance; elimination from Squash into
-- computational Set data is intentionally unavailable.
data Squash (A : Set) : Prop where
  squash : A -> Squash A

KleeneTrace : Nat -> Nat -> Nat -> Nat -> Set
KleeneTrace program input fuel output =
  qStep program input fuel ≡ halt output

-- CT is proposition-valued: both the program witness and each
-- per-input fuel witness live beneath truncation. No computational Sigma
-- witness is exposed by the CT interface.
CT : (Nat -> Nat) -> Prop
CT f =
  Squash
    (Σ Nat
      (λ program ->
        (n : Nat) ->
        Σ Nat
          (λ fuel -> KleeneTrace program n fuel (f n))))

-- The MLTT term grammar mirrors Pédrot's one-universe fragment, including
-- the three quotation primitives. Binders use de Bruijn indices.
data MLTTSort : Set where
  mlSet : MLTTSort

data MLTTTerm : Set where
  mlRel       : Nat -> MLTTTerm
  mlSort      : MLTTSort -> MLTTTerm
  mlProd      : MLTTTerm -> MLTTTerm -> MLTTTerm
  mlLambda    : MLTTTerm -> MLTTTerm -> MLTTTerm
  mlApp       : MLTTTerm -> MLTTTerm -> MLTTTerm
  mlNatTy     : MLTTTerm
  mlZero      : MLTTTerm
  mlSucc      : MLTTTerm -> MLTTTerm
  mlNatElim   : MLTTTerm -> MLTTTerm -> MLTTTerm -> MLTTTerm -> MLTTTerm
  mlEmptyTy   : MLTTTerm
  mlEmptyElim : MLTTTerm -> MLTTTerm -> MLTTTerm
  mlSigma     : MLTTTerm -> MLTTTerm -> MLTTTerm
  mlPair      : MLTTTerm -> MLTTTerm -> MLTTTerm -> MLTTTerm -> MLTTTerm
  mlFst       : MLTTTerm -> MLTTTerm
  mlSnd       : MLTTTerm -> MLTTTerm
  mlId        : MLTTTerm -> MLTTTerm -> MLTTTerm -> MLTTTerm
  mlRefl      : MLTTTerm -> MLTTTerm -> MLTTTerm
  mlIdElim    : MLTTTerm -> MLTTTerm -> MLTTTerm -> MLTTTerm -> MLTTTerm -> MLTTTerm -> MLTTTerm
  mlQuote     : MLTTTerm -> MLTTTerm
  mlStep      : MLTTTerm -> MLTTTerm -> MLTTTerm
  mlReflect   : MLTTTerm -> MLTTTerm -> MLTTTerm

mlUpRen : (Nat -> Nat) -> Nat -> Nat
mlUpRen rho zero = zero
mlUpRen rho (suc n) = suc (rho n)

mutual
  mlRename : (Nat -> Nat) -> MLTTTerm -> MLTTTerm
  mlRename rho (mlRel n) = mlRel (rho n)
  mlRename rho (mlSort s) = mlSort s
  mlRename rho (mlProd a b) =
    mlProd (mlRename rho a) (mlRename (mlUpRen rho) b)
  mlRename rho (mlLambda a t) =
    mlLambda (mlRename rho a) (mlRename (mlUpRen rho) t)
  mlRename rho (mlApp f x) = mlApp (mlRename rho f) (mlRename rho x)
  mlRename rho mlNatTy = mlNatTy
  mlRename rho mlZero = mlZero
  mlRename rho (mlSucc n) = mlSucc (mlRename rho n)
  mlRename rho (mlNatElim p z s n) =
    mlNatElim (mlRename (mlUpRen rho) p)
      (mlRename rho z) (mlRename rho s) (mlRename rho n)
  mlRename rho mlEmptyTy = mlEmptyTy
  mlRename rho (mlEmptyElim p e) =
    mlEmptyElim (mlRename (mlUpRen rho) p) (mlRename rho e)
  mlRename rho (mlSigma a b) =
    mlSigma (mlRename rho a) (mlRename (mlUpRen rho) b)
  mlRename rho (mlPair a b x y) =
    mlPair (mlRename rho a) (mlRename (mlUpRen rho) b)
      (mlRename rho x) (mlRename rho y)
  mlRename rho (mlFst p) = mlFst (mlRename rho p)
  mlRename rho (mlSnd p) = mlSnd (mlRename rho p)
  mlRename rho (mlId a x y) =
    mlId (mlRename rho a) (mlRename rho x) (mlRename rho y)
  mlRename rho (mlRefl a x) = mlRefl (mlRename rho a) (mlRename rho x)
  mlRename rho (mlIdElim a x p hr y e) =
    mlIdElim (mlRename rho a) (mlRename rho x)
      (mlRename (mlUpRen (mlUpRen rho)) p)
      (mlRename rho hr) (mlRename rho y) (mlRename rho e)
  mlRename rho (mlQuote t) = mlQuote (mlRename rho t)
  mlRename rho (mlStep t u) = mlStep (mlRename rho t) (mlRename rho u)
  mlRename rho (mlReflect t u) = mlReflect (mlRename rho t) (mlRename rho u)

mlShift : MLTTTerm -> MLTTTerm
mlShift = mlRename suc

-- Pédrot's closedness convention ignores lambda annotations and pair types.
mlClosedn : Nat -> MLTTTerm -> Bool
mlClosedn depth (mlRel index) = natLeBool (suc index) depth
mlClosedn depth (mlSort _) = True
mlClosedn depth (mlProd a b) =
  mlClosedn depth a && mlClosedn (suc depth) b
mlClosedn depth (mlLambda _ body) = mlClosedn (suc depth) body
mlClosedn depth (mlApp f x) = mlClosedn depth f && mlClosedn depth x
mlClosedn depth mlNatTy = True
mlClosedn depth mlZero = True
mlClosedn depth (mlSucc n) = mlClosedn depth n
mlClosedn depth (mlNatElim p z s n) =
  mlClosedn (suc depth) p && mlClosedn depth z &&
  mlClosedn depth s && mlClosedn depth n
mlClosedn depth mlEmptyTy = True
mlClosedn depth (mlEmptyElim p e) =
  mlClosedn (suc depth) p && mlClosedn depth e
mlClosedn depth (mlSigma a b) =
  mlClosedn depth a && mlClosedn (suc depth) b
mlClosedn depth (mlPair _ _ x y) =
  mlClosedn depth x && mlClosedn depth y
mlClosedn depth (mlFst p) = mlClosedn depth p
mlClosedn depth (mlSnd p) = mlClosedn depth p
mlClosedn depth (mlId a x y) =
  mlClosedn depth a && mlClosedn depth x && mlClosedn depth y
mlClosedn depth (mlRefl a x) = mlClosedn depth a && mlClosedn depth x
mlClosedn depth (mlIdElim a x p hr y e) =
  mlClosedn depth a && mlClosedn depth x &&
  mlClosedn (suc (suc depth)) p &&
  mlClosedn depth hr && mlClosedn depth y && mlClosedn depth e
mlClosedn depth (mlQuote t) = mlClosedn depth t
mlClosedn depth (mlStep t u) = mlClosedn depth t && mlClosedn depth u
mlClosedn depth (mlReflect t u) = mlClosedn depth t && mlClosedn depth u

-- Deep normal/neutral test, structurally matching Pédrot's dnf/dne grammar.
mlIsNf : Bool -> MLTTTerm -> Bool
mlIsNf neutral (mlRel _) = True
mlIsNf neutral (mlSort _) = not neutral
mlIsNf neutral (mlProd a b) =
  not neutral && mlIsNf False a && mlIsNf False b
mlIsNf neutral (mlLambda _ body) = not neutral && mlIsNf False body
mlIsNf neutral (mlApp f x) = mlIsNf True f && mlIsNf False x
mlIsNf neutral mlNatTy = not neutral
mlIsNf neutral mlZero = not neutral
mlIsNf neutral (mlSucc n) = not neutral && mlIsNf False n
mlIsNf neutral (mlNatElim p z s n) =
  not neutral && mlIsNf False p && mlIsNf False z &&
  mlIsNf False s && mlIsNf True n
mlIsNf neutral mlEmptyTy = not neutral
mlIsNf neutral (mlEmptyElim p e) =
  not neutral && mlIsNf False p && mlIsNf True e
mlIsNf neutral (mlSigma a b) =
  not neutral && mlIsNf False a && mlIsNf False b
mlIsNf neutral (mlPair _ _ x y) =
  not neutral && mlIsNf False x && mlIsNf False y
mlIsNf neutral (mlFst p) = mlIsNf True p
mlIsNf neutral (mlSnd p) = mlIsNf True p
mlIsNf neutral (mlId a x y) =
  not neutral && mlIsNf False a && mlIsNf False x && mlIsNf False y
mlIsNf neutral (mlRefl a x) =
  not neutral && mlIsNf False a && mlIsNf False x
mlIsNf neutral (mlIdElim a x p hr y e) =
  not neutral && mlIsNf False a && mlIsNf False x &&
  mlIsNf False p && mlIsNf False hr && mlIsNf False y && mlIsNf True e
mlIsNf neutral (mlQuote t) =
  mlIsNf False t && not (mlClosedn zero t)
mlIsNf neutral (mlStep t u) =
  mlIsNf False t && mlIsNf False u &&
  (not (mlClosedn zero t) || not (mlClosedn zero u))
mlIsNf neutral (mlReflect t u) =
  mlIsNf False t && mlIsNf False u &&
  (not (mlClosedn zero t) || not (mlClosedn zero u))

mlPairCode : Nat -> Nat -> Nat
mlPairCode a b =
  let diagonal = a + b
  in diagonal * suc diagonal + b + b

mlCode1 : Nat -> Nat -> Nat
mlCode1 tag a = mlPairCode tag a

mlCode2 : Nat -> Nat -> Nat -> Nat
mlCode2 tag a b = mlPairCode tag (mlPairCode a b)

mlCode3 : Nat -> Nat -> Nat -> Nat -> Nat
mlCode3 tag a b c = mlPairCode tag (mlPairCode a (mlPairCode b c))

mlCode4 : Nat -> Nat -> Nat -> Nat -> Nat -> Nat
mlCode4 tag a b c d =
  mlPairCode tag (mlPairCode a (mlPairCode b (mlPairCode c d)))

mlCode6 : Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat
mlCode6 tag a b c d e f =
  mlPairCode tag
    (mlPairCode a (mlPairCode b (mlPairCode c
      (mlPairCode d (mlPairCode e f)))))

mlEncode : MLTTTerm -> Nat
mlEncode (mlRel n) = mlCode1 0 n
mlEncode (mlSort mlSet) = mlCode1 1 0
mlEncode (mlProd a b) = mlCode2 2 (mlEncode a) (mlEncode b)
mlEncode (mlLambda a t) = mlCode2 3 (mlEncode a) (mlEncode t)
mlEncode (mlApp f x) = mlCode2 4 (mlEncode f) (mlEncode x)
mlEncode mlNatTy = mlCode1 5 0
mlEncode mlZero = mlCode1 6 0
mlEncode (mlSucc n) = mlCode1 7 (mlEncode n)
mlEncode (mlNatElim p z s n) =
  mlCode4 8 (mlEncode p) (mlEncode z) (mlEncode s) (mlEncode n)
mlEncode mlEmptyTy = mlCode1 9 0
mlEncode (mlEmptyElim p e) = mlCode2 10 (mlEncode p) (mlEncode e)
mlEncode (mlSigma a b) = mlCode2 11 (mlEncode a) (mlEncode b)
mlEncode (mlPair a b x y) =
  mlCode4 12 (mlEncode a) (mlEncode b) (mlEncode x) (mlEncode y)
mlEncode (mlFst p) = mlCode1 13 (mlEncode p)
mlEncode (mlSnd p) = mlCode1 14 (mlEncode p)
mlEncode (mlId a x y) =
  mlCode3 15 (mlEncode a) (mlEncode x) (mlEncode y)
mlEncode (mlRefl a x) = mlCode2 16 (mlEncode a) (mlEncode x)
mlEncode (mlIdElim a x p hr y e) =
  mlCode6 17 (mlEncode a) (mlEncode x) (mlEncode p)
    (mlEncode hr) (mlEncode y) (mlEncode e)
mlEncode (mlQuote t) = mlCode1 18 (mlEncode t)
mlEncode (mlStep t u) = mlCode2 19 (mlEncode t) (mlEncode u)
mlEncode (mlReflect t u) = mlCode2 20 (mlEncode t) (mlEncode u)

mlNumeral : Nat -> MLTTTerm
mlNumeral zero = mlZero
mlNumeral (suc n) = mlSucc (mlNumeral n)

data MLTTNatView : Set where
  mlNotNumeral : MLTTNatView
  mlNumeralValue : Nat -> MLTTNatView

mlViewNat : MLTTTerm -> MLTTNatView
mlViewNat mlZero = mlNumeralValue zero
mlViewNat (mlSucc n) with mlViewNat n
... | mlNumeralValue k = mlNumeralValue (suc k)
... | mlNotNumeral = mlNotNumeral
mlViewNat _ = mlNotNumeral

-- Erase type annotations before assigning object-language codes.
-- Pédrot's full erase also contracts eta-expanded functions and pairs. This
-- local fragment canonicalizes annotations; it does not claim eta contraction.
mlErase : MLTTTerm -> MLTTTerm
mlErase (mlRel n) = mlRel n
mlErase (mlSort s) = mlSort s
mlErase (mlProd a b) = mlProd (mlErase a) (mlErase b)
mlErase (mlLambda _ body) = mlLambda (mlSort mlSet) (mlErase body)
mlErase (mlApp f x) = mlApp (mlErase f) (mlErase x)
mlErase mlNatTy = mlNatTy
mlErase mlZero = mlZero
mlErase (mlSucc n) = mlSucc (mlErase n)
mlErase (mlNatElim p z s n) =
  mlNatElim (mlErase p) (mlErase z) (mlErase s) (mlErase n)
mlErase mlEmptyTy = mlEmptyTy
mlErase (mlEmptyElim p e) = mlEmptyElim (mlErase p) (mlErase e)
mlErase (mlSigma a b) = mlSigma (mlErase a) (mlErase b)
mlErase (mlPair _ _ x y) =
  mlPair (mlSort mlSet) (mlSort mlSet) (mlErase x) (mlErase y)
mlErase (mlFst p) = mlFst (mlErase p)
mlErase (mlSnd p) = mlSnd (mlErase p)
mlErase (mlId a x y) = mlId (mlErase a) (mlErase x) (mlErase y)
mlErase (mlRefl a x) = mlRefl (mlErase a) (mlErase x)
mlErase (mlIdElim a x p hr y e) =
  mlIdElim (mlErase a) (mlErase x) (mlErase p)
    (mlErase hr) (mlErase y) (mlErase e)
mlErase (mlQuote t) = mlQuote (mlErase t)
mlErase (mlStep t u) = mlStep (mlErase t) (mlErase u)
mlErase (mlReflect t u) = mlReflect (mlErase t) (mlErase u)

mlQuoteKernel : MLTTTerm -> MLTTTerm
mlQuoteKernel t with mlClosedn zero t | mlIsNf False t
... | True | True = mlNumeral (mlEncode (mlErase t))
... | _ | _ = mlQuote t

mlQuoteClosedDnfRule :
  (t : MLTTTerm) ->
  mlClosedn zero t ≡ True ->
  mlIsNf False t ≡ True ->
  mlQuoteKernel t ≡ mlNumeral (mlEncode (mlErase t))
mlQuoteClosedDnfRule t closed normal rewrite closed | normal = refl

mlQuoteOpenStuck :
  mlQuoteKernel (mlRel zero) ≡ mlQuote (mlRel zero)
mlQuoteOpenStuck = refl

mlQuoteRedexStuck :
  mlQuoteKernel (mlApp (mlLambda mlNatTy (mlRel zero)) mlZero) ≡
  mlQuote (mlApp (mlLambda mlNatTy (mlRel zero)) mlZero)
mlQuoteRedexStuck = refl

mlQuoteErasesLambdaAnnotation :
  mlQuoteKernel (mlLambda mlNatTy (mlRel zero)) ≡
  mlQuoteKernel (mlLambda (mlSort mlSet) (mlRel zero))
mlQuoteErasesLambdaAnnotation = refl

mlQuoteErasesPairAnnotations :
  mlQuoteKernel (mlPair mlNatTy mlNatTy mlZero mlZero) ≡
  mlQuoteKernel (mlPair (mlSort mlSet) (mlSort mlSet) mlZero mlZero)
mlQuoteErasesPairAnnotations = refl

record MLTTKleeneRun (program input : Nat) : Set where
  no-eta-equality
  constructor mkMLTTKleeneRun
  field
    mlRunFuel : Nat
    mlRunOutput : Nat
    mlRunEvidence : KleeneTrace program input mlRunFuel mlRunOutput

data MLTTOption (A : Set) : Set where
  mlNone : MLTTOption A
  mlSome : A -> MLTTOption A

-- Search fuel in increasing order. The returned trace therefore has least
-- fuel among all terminating runs visible within the supplied bound.
mlFindKleeneRun :
  (program input bound : Nat) -> MLTTOption (MLTTKleeneRun program input)
mlFindKleeneRun program input zero = mlNone
mlFindKleeneRun program input (suc bound)
  with mlFindKleeneRun program input bound
... | mlSome run = mlSome run
... | mlNone with qStep program input bound in stepEq
...   | pending = mlNone
...   | halt output = mlSome (mkMLTTKleeneRun bound output stepEq)

mlNoRunBeforeFirstStep :
  (program input : Nat) ->
  mlFindKleeneRun program input (suc zero) ≡ mlNone
mlNoRunBeforeFirstStep program input = refl

mlPartialNatType : MLTTTerm
mlPartialNatType = mlProd mlNatTy (mlShift mlNatTy)

mlTAnd : MLTTTerm -> MLTTTerm -> MLTTTerm
mlTAnd a b = mlSigma a (mlShift b)

mlIsValue : MLTTTerm -> MLTTTerm -> MLTTTerm
mlIsValue partial value = mlId mlNatTy partial (mlSucc value)

mlIsNil : MLTTTerm -> MLTTTerm
mlIsNil partial = mlId mlNatTy partial mlZero

mlShiftPartial : MLTTTerm -> MLTTTerm
mlShiftPartial partial =
  mlLambda mlNatTy
    (mlApp (mlShift partial) (mlSucc (mlRel zero)))

-- Object-language T(p,n,k,v), represented in the dependent MLTT syntax.
mlKleeneEvalType : MLTTTerm -> MLTTTerm -> MLTTTerm -> MLTTTerm
mlKleeneEvalType partial fuel value =
  mlApp
    (mlNatElim
      (mlProd mlPartialNatType (mlShift (mlSort mlSet)))
      (mlLambda mlPartialNatType
        (mlIsValue (mlApp (mlRel zero) mlZero) (mlShift value)))
      (mlLambda mlNatTy
        (mlLambda (mlProd mlPartialNatType (mlShift (mlSort mlSet)))
          (mlLambda mlPartialNatType
            (mlTAnd
              (mlIsNil (mlApp (mlRel zero) mlZero))
              (mlApp (mlRel (suc zero))
                (mlShiftPartial (mlRel zero)))))))
      fuel)
    partial

mlQEvalType : Nat -> Nat -> MLTTTerm
mlQEvalType zero value =
  mlId mlNatTy (mlSucc (mlNumeral value)) (mlSucc (mlNumeral value))
mlQEvalType (suc fuel) value =
  mlTAnd (mlId mlNatTy mlZero mlZero) (mlQEvalType fuel value)

-- Canonical MLTT proof term for qStep's nil^k · succ(value) trace.
mlQEvalTerm : Nat -> Nat -> MLTTTerm
mlQEvalTerm zero value =
  mlRefl mlNatTy (mlSucc (mlNumeral value))
mlQEvalTerm (suc fuel) value =
  mlPair (mlId mlNatTy mlZero mlZero) (mlQEvalType fuel value)
    (mlRefl mlNatTy mlZero) (mlQEvalTerm fuel value)

mlStepReady : MLTTTerm -> MLTTTerm -> Bool
mlStepReady program input =
  mlClosedn zero program && mlIsNf False program &&
  mlClosedn zero input && mlIsNf False input

-- The step primitive reduces to the first visible halting fuel, or remains
-- neutral when inputs are open/non-normal or the bounded search finds none.
mlStepKernelSearch : MLTTTerm -> MLTTTerm -> Nat -> Nat -> MLTTTerm
mlStepKernelSearch program input n bound
  with mlFindKleeneRun (mlEncode (mlErase program)) n bound
... | mlSome run = mlNumeral (MLTTKleeneRun.mlRunFuel run)
... | mlNone = mlStep program input

mlStepKernel : MLTTTerm -> MLTTTerm -> Nat -> MLTTTerm
mlStepKernel program input bound
  with mlStepReady program input | mlViewNat input
... | True | mlNumeralValue n =
  mlStepKernelSearch program input n bound
... | _ | _ = mlStep program input

-- reflect returns the canonical MLTT trace term for the same first halting
-- run that step reports. mlQEvalTerm is the syntax-level trace certificate.
mlReflectKernelSearch : MLTTTerm -> MLTTTerm -> Nat -> Nat -> MLTTTerm
mlReflectKernelSearch program input n bound
  with mlFindKleeneRun (mlEncode (mlErase program)) n bound
... | mlSome run = mlQEvalTerm (MLTTKleeneRun.mlRunFuel run) (MLTTKleeneRun.mlRunOutput run)
... | mlNone = mlReflect program input

mlReflectKernel : MLTTTerm -> MLTTTerm -> Nat -> MLTTTerm
mlReflectKernel program input bound
  with mlStepReady program input | mlViewNat input
... | True | mlNumeralValue n =
  mlReflectKernelSearch program input n bound
... | _ | _ = mlReflect program input

record MLTTProgramRealizes (program : MLTTTerm) (f : Nat -> Nat) : Set where
  no-eta-equality
  field
    mlProgramClosed : mlClosedn zero program ≡ True
    mlProgramDnf : mlIsNf False program ≡ True
    mlProgramRuns :
      (n : Nat) ->
      Σ Nat (λ fuel -> KleeneTrace (mlEncode (mlErase program)) n fuel (f n))

mlttProgramCT :
  (program : MLTTTerm) (f : Nat -> Nat) ->
  MLTTProgramRealizes program f -> CT f
mlttProgramCT program f realizes =
  squash
    (mlEncode (mlErase program) Σ,
      λ n -> MLTTProgramRealizes.mlProgramRuns realizes n)

-- Constructive dependent choice over a sequence of possibly distinct fibres.
-- Each successor selector is explicit Sigma-style witness data; recursion on
-- Nat assembles the sequence without a dependent-choice postulate.
ddcNat : ∀ {X : Nat -> Set} (r : ∀ n -> X n -> X (suc n) -> Set) (x0 : X zero) ->
         (∀ n (x : X n) -> Exists (X (suc n)) (\ y -> r n x y)) ->
         Exists (∀ n -> X n)
           (\ seqFn -> AffPair (seqFn zero ≡ x0)
             (∀ n -> r n (seqFn n) (seqFn (suc n))))
ddcNat {X} r x0 step = witness seqFn (MkAffPair refl prfStep)
  where
    seqFn : ∀ n -> X n
    seqFn zero    = x0
    seqFn (suc n) = Exists.val (step n (seqFn n))

    prfStep : ∀ n -> r n (seqFn n) (seqFn (suc n))
    prfStep n = Exists.prf (step n (seqFn n))

@0 inductiveInvariantDC :
  ∀ {a : Set} (inv : a -> Set) (stepFn : a -> a) (x0 : a) ->
  inv x0 ->
  (∀ x -> inv x -> inv (stepFn x)) ->
  (seqFn : Nat -> a) ->
  seqFn zero ≡ x0 ->
  (∀ n -> seqFn (suc n) ≡ stepFn (seqFn n)) ->
  ∀ n -> inv (seqFn n)
inductiveInvariantDC inv _ x0 initOk _ seqFn eq0 _ zero =
  bendRwt inv (eqSym eq0) initOk
inductiveInvariantDC inv stepFn x0 initOk stepOk seqFn eq0 eqStep (suc n) =
  bendRwt inv (eqSym (eqStep n))
    (stepOk (seqFn n)
      (inductiveInvariantDC inv stepFn x0 initOk stepOk seqFn eq0 eqStep n))

-- Lift a representative-level function once. qrec discharges every later
-- representative-independence proof from this single respectfulness premise.
@0 quotientConstantTransport :
  ∀ {a b : Level} {A : Set a} {B : Set b} {x y : A} ->
  (p : x ≡ y) -> (v : B) ->
  subst (λ _ -> B) p v ≡ v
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

  open import Agda.Builtin.Reflection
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
  searchContext _ [] _ =
    typeError
      (strErr "reflectedRewrite: no local equality or quotient relation witness matches this goal" ∷ [])
  searchContext index (_ ∷ rest) hole =
    catchTC
      (tryCandidate index hole)
      (searchContext (suc index) rest hole)

  macro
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


-- Dependent choice over an arbitrary explicitly indexed family.
-- This is witness projection, not a set-theoretic choice postulate.
acChoice : ∀ {A : Set} {B : A -> Set} {R : ∀ x -> B x -> Set} ->
           (∀ x -> Exists (B x) (R x)) ->
           Exists ((x : A) -> B x) (\ f -> ∀ x -> R x (f x))
acChoice choices =
  witness
    (\ x -> Exists.val (choices x))
    (\ x -> Exists.prf (choices x))

-- Countable dependent choice / AC-N, stated directly over X : Nat -> Set.
acChoiceN : ∀ {X : Nat -> Set} {P : (n : Nat) -> X n -> Set} ->
            (∀ n -> Exists (X n) (P n)) ->
            Exists ((n : Nat) -> X n) (\ f -> ∀ n -> P n (f n))
acChoiceN choices =
  witness
    (\ n -> Exists.val (choices n))
    (\ n -> Exists.prf (choices n))

dcNat : ∀ {a : Set} (r : a -> a -> Set) (x0 : a) ->
        (∀ x -> Exists a (\ y -> r x y)) ->
        Exists (Nat -> a)
          (\ seqFn -> AffPair (seqFn zero ≡ x0)
            (∀ n -> r (seqFn n) (seqFn (suc n))))
dcNat {a} r x0 step =
  ddcNat {X = \ _ -> a} (\ _ -> r) x0 (\ _ -> step)

open CanonicalLearnerSemantics public

canonicalLearnerSemantics : CanonicalLearnerSemantics
canonicalLearnerSemantics =
  mkCanonicalLearnerSemantics qStepStationary qStepSmn


-- One generic affine split; caller supplies a duplicator for a permitted scalar.
withPair : ∀ {a b c : Set} -> (a × b) -> (a -> b -> c) -> c
withPair (x , y) k = k x y

split2 :
  ∀ {a b : Set} ->
  (a -> a × a) -> a -> (a -> a -> b) -> b
split2 duplicate x k = withPair (duplicate x) k

@0 split2Spec :
  ∀ {@0 a b : Set}
    (duplicate : a -> a × a) ->
    (∀ x -> duplicate x ≡ (x , x)) ->
    (x : a) -> (k : a -> a -> b) ->
    split2 duplicate x k ≡ k x x
split2Spec duplicate duplicateSpec x k =
  bendRwt (λ p -> withPair p k ≡ k x x)
    (eqSym (duplicateSpec x)) refl

{-# COMPILE AGDA2HS withPair #-}
{-# COMPILE AGDA2HS split2 #-}



-- ============================================================================
-- SECTION II. PHILOX4X32-10
--
-- Pure Agda specification of Random123 Philox4x32-10. Arithmetic is performed
-- in Nat, with every word explicitly truncated to 32 bits. This gives Agda a
-- reducible specification and keeps the Haskell extraction on the same code.
-- The 128-bit counter is addressed directly; RandomGen.split is not involved.
-- ============================================================================

-- Haskell Natural (Agda Nat) is abstract in extracted Haskell, so its
-- constructors are intentionally not pattern-matched here. Use its Integral
-- operations and fixed bounded folds instead.
word32 : Nat -> Nat
word32 value = mod value 4294967296

word32Half : Nat -> Nat
word32Half value = div value 2

word32Odd : Nat -> Bool
word32Odd value = mod value 2 == 1

xorBit32 : Bool -> Bool -> Bool
xorBit32 False False = False
xorBit32 False True = True
xorBit32 True False = True
xorBit32 True True = False

xorWord32Step32 :
  Nat × (Nat × (Nat × Nat)) ->
  Nat ->
  Nat × (Nat × (Nat × Nat))
xorWord32Step32 (acc , (left , (right , place))) _ =
  let (leftQuotient , leftBit) = divMod left 2
      (rightQuotient , rightBit) = divMod right 2
      bit = xorBit32 (leftBit == 1) (rightBit == 1)
      contribution = if bit then place else 0
  in (acc + contribution ,
      (leftQuotient , (rightQuotient , place + place)))

xorWord32 : Nat -> Nat -> Nat
xorWord32 left right =
  let (result , _) =
        foldl' xorWord32Step32
          (0 , (word32 left , (word32 right , 1)))
          (enumFromTo 0 31)
  in result

philoxMulHiLo32 : Nat -> Nat -> Nat × Nat
philoxMulHiLo32 left right =
  divMod (word32 left * word32 right) 4294967296

philoxRound32 :
  Nat -> Nat -> Nat ->
  Nat × (Nat × (Nat × Nat)) ->
  Nat × (Nat × (Nat × Nat))
philoxRound32 key0 key1 round (c0 , (c1 , (c2 , c3))) =
  split2 dupNat round (\ round0 round1 ->
    let roundKey0 = word32 (key0 + 2654435769 * round0)
        roundKey1 = word32 (key1 + 3144134277 * round1)
    in withPair (philoxMulHiLo32 c0 3528531795) (\ hi0 lo0 ->
       withPair (philoxMulHiLo32 c2 3449720151) (\ hi1 lo1 ->
         (xorWord32 (xorWord32 hi1 c1) roundKey0 ,
           (lo1 ,
             (xorWord32 (xorWord32 hi0 c3) roundKey1 , lo0))))))

philoxRoundStep32 :
  Nat -> Nat ->
  Nat × (Nat × (Nat × (Nat × Nat))) ->
  Nat ->
  Nat × (Nat × (Nat × (Nat × Nat)))
philoxRoundStep32 key0 key1 (round , counter) _ =
  (round + 1 , philoxRound32 key0 key1 round counter)

philoxRounds32 :
  Nat -> Nat -> Nat -> Nat ->
  Nat × (Nat × (Nat × Nat)) ->
  Nat × (Nat × (Nat × Nat))
philoxRounds32 rounds key0 key1 round counter =
  if rounds == 0 then counter
  else
    snd (foldl' (philoxRoundStep32 key0 key1)
      (round , counter) (enumFromTo 1 rounds))

philox4x32Core :
  Nat -> Nat -> Nat -> Nat -> Nat -> Nat ->
  Nat × (Nat × (Nat × Nat))
philox4x32Core key0 key1 c0 c1 c2 c3 =
  philoxRounds32 10 (word32 key0) (word32 key1) 0
    (word32 c0 , (word32 c1 , (word32 c2 , word32 c3)))

-- All extracted entry points share this single pure Agda implementation.
{-# COMPILE AGDA2HS word32 #-}
{-# COMPILE AGDA2HS word32Half #-}
{-# COMPILE AGDA2HS word32Odd #-}
{-# COMPILE AGDA2HS xorBit32 #-}
{-# COMPILE AGDA2HS xorWord32Step32 #-}
{-# COMPILE AGDA2HS xorWord32 #-}
{-# COMPILE AGDA2HS philoxMulHiLo32 #-}
{-# COMPILE AGDA2HS philoxRound32 #-}
{-# COMPILE AGDA2HS philoxRoundStep32 #-}
{-# COMPILE AGDA2HS philoxRounds32 #-}
{-# COMPILE AGDA2HS philox4x32Core #-}

intToWord32 : Int -> Nat
intToWord32 value = word32 (unsafeIntToNat value)

{-# COMPILE AGDA2HS intToWord32 #-}

philoxWord32ToInt : Nat -> Int
philoxWord32ToInt value = Haskell.Prelude.integerToInt (Haskell.Prelude.Integer.pos (word32 value))

philoxWordsToInt :
  Nat × (Nat × (Nat × Nat)) ->
  Int × (Int × (Int × Int))
philoxWordsToInt (w0 , (w1 , (w2 , w3))) =
  (philoxWord32ToInt w0 ,
    (philoxWord32ToInt w1 ,
      (philoxWord32ToInt w2 , philoxWord32ToInt w3)))

philox4x32Ten :
  Int -> Int -> Nat -> Nat -> Nat -> Nat ->
  Int × (Int × (Int × Int))
philox4x32Ten key0 key1 c0 c1 c2 c3 =
  philoxWordsToInt
    (philox4x32Core
      (intToWord32 key0) (intToWord32 key1)
      (word32 c0) (word32 c1) (word32 c2) (word32 c3))

{-# COMPILE AGDA2HS philoxWord32ToInt #-}
{-# COMPILE AGDA2HS philoxWordsToInt #-}
{-# COMPILE AGDA2HS philox4x32Ten #-}

-- ============================================================================ 
-- SECTION III. RNN LEARNER + ITERATIVE CHAD RUNTIME
-- ============================================================================

-- Machine Int is used for signed keys/seeds. Nat carries nonnegative counters,
-- lengths and action indices. Continuous model quantities use Prelude Double.
-- No fixed-point scale or representation selector exists in this runtime.

-- The first Philox lane is uniform on [0,1); its centered form is uniform
-- on [-1,1). Conversion to Double is exact for all 32-bit lane values.
philoxWord32UnitDouble : Nat -> Double
philoxWord32UnitDouble value =
  primFloatTimes (primNatToFloat (word32 value))
    2.3283064365386962890625e-10

philoxWord32CenteredDouble : Nat -> Double
philoxWord32CenteredDouble value =
  primFloatMinus
    (primFloatTimes (primNatToFloat (word32 value))
      4.656612873077392578125e-10)
    1.0

philoxFirstNat : Nat × (Nat × (Nat × Nat)) -> Nat
philoxFirstNat (first , _) = first

philoxSecondNat : Nat × (Nat × (Nat × Nat)) -> Nat
philoxSecondNat (_ , (second , _)) = second

philoxFirstUnit :
  Int -> Int -> Nat -> Nat -> Nat -> Nat -> Double
philoxFirstUnit key0 key1 episode stepIndex site block =
  philoxWord32UnitDouble
    (philoxFirstNat
      (philox4x32Core
        (intToWord32 key0) (intToWord32 key1)
        (word32 episode) (word32 stepIndex)
        (word32 site) (word32 block)))

philoxFirstCentered :
  Int -> Int -> Nat -> Nat -> Nat -> Nat -> Double
philoxFirstCentered key0 key1 episode stepIndex site block =
  philoxWord32CenteredDouble
    (philoxFirstNat
      (philox4x32Core
        (intToWord32 key0) (intToWord32 key1)
        (word32 episode) (word32 stepIndex)
        (word32 site) (word32 block)))

philoxFirstTwoCentered :
  Int -> Int -> Nat -> Nat -> Nat -> Nat -> Double × Double
philoxFirstTwoCentered key0 key1 episode stepIndex site block =
  let words = philox4x32Core
        (intToWord32 key0) (intToWord32 key1)
        (word32 episode) (word32 stepIndex)
        (word32 site) (word32 block)
  in (philoxWord32CenteredDouble (philoxFirstNat words) ,
      philoxWord32CenteredDouble (philoxSecondNat words))

{-# COMPILE AGDA2HS philoxWord32UnitDouble #-}
{-# COMPILE AGDA2HS philoxWord32CenteredDouble #-}
{-# COMPILE AGDA2HS philoxFirstNat #-}
{-# COMPILE AGDA2HS philoxSecondNat #-}
{-# COMPILE AGDA2HS philoxFirstUnit #-}
{-# COMPILE AGDA2HS philoxFirstCentered #-}
{-# COMPILE AGDA2HS philoxFirstTwoCentered #-}



absAff : Double -> Double
absAff x = if x < 0.0 then 0.0 - x else x

signAff : Double -> Double
signAff x =
  if x < 0.0 then 0.0 - 1.0
  else if x > 0.0 then 1.0 else 0.0

minDouble : Double -> Double -> Double
minDouble a b = if a < b then a else b

maxDouble : Double -> Double -> Double
maxDouble a b = if a < b then b else a

appendList : List a -> List a -> List a
appendList [] ys = ys
appendList (x ∷ xs) ys = x ∷ appendList xs ys

listZerosDouble : Nat -> List Double
listZerosDouble n = map (λ _ -> 0.0) (enumFromTo 1 n)

listSumDouble : List Double -> Double
listSumDouble [] = 0.0
listSumDouble (x ∷ xs) = x + listSumDouble xs

listAtDouble : Nat -> Double -> List Double -> Double
listAtDouble index fallback values =
  snd (foldl' advance (values , fallback) (enumFromTo 0 index))
  where
    advance : List Double × Double -> Nat -> List Double × Double
    advance ([] , result) _ = ([] , result)
    advance ((value ∷ rest) , result) position =
      if position == index then (rest , value) else (rest , result)

{-# COMPILE AGDA2HS absAff #-}
{-# COMPILE AGDA2HS signAff #-}
{-# COMPILE AGDA2HS minDouble #-}
{-# COMPILE AGDA2HS maxDouble #-}
{-# COMPILE AGDA2HS appendList #-}
{-# COMPILE AGDA2HS listZerosDouble #-}
{-# COMPILE AGDA2HS listSumDouble #-}
{-# COMPILE AGDA2HS listAtDouble #-}
{-# COMPILE AGDA2HS dropFour #-}
{-# COMPILE AGDA2HS dropNine #-}
{-# COMPILE AGDA2HS ensureNonEmpty #-}

record Hyper : Set where
  no-eta-equality; pattern
  constructor MkHyper
  field
    gamma lambda tau munchausenAlpha learningRate beta2 l2Decay noiseScale : Double
open Hyper public

withHyper :
  ∀ {a : Set} -> Hyper ->
  (Double -> Double -> Double -> Double -> Double -> Double -> Double -> Double -> a) -> a
withHyper (MkHyper gm la t alpha lr b2 wd sigma) k =
  k gm la t alpha lr b2 wd sigma

{-# COMPILE AGDA2HS Hyper #-}
{-# COMPILE AGDA2HS withHyper #-}

champHyper : Hyper
champHyper = MkHyper 1.0 0.95 1.0 1.0 0.001 0.99995 0.0001 0.5

{-# COMPILE AGDA2HS champHyper #-}

record ParamState : Set where
  no-eta-equality; pattern
  constructor MkParam
  field
    pWeight pTrace pEnvelope : Double
open ParamState public

withParam : ∀ {a : Set} -> ParamState -> (Double -> Double -> Double -> a) -> a
withParam (MkParam w e g) k = k w e g

{-# COMPILE AGDA2HS ParamState #-}
{-# COMPILE AGDA2HS withParam #-}

data MinGruFrame : Set where
  MkMinGruFrame : Double -> Double -> List Double -> MinGruFrame

{-# COMPILE AGDA2HS MinGruFrame #-}

withMinGruFrame :
  ∀ {a : Set} -> MinGruFrame ->
  (Double -> Double -> List Double -> a) -> a
withMinGruFrame (MkMinGruFrame x0 x1 noise) k = k x0 x1 noise

{-# COMPILE AGDA2HS withMinGruFrame #-}

data Model : Set where
  MkModel :
    List ParamState -> List MinGruFrame ->
    Double -> Double -> Bool -> Nat -> Model

{-# COMPILE AGDA2HS Model #-}

withModel :
  ∀ {a : Set} -> Model ->
  (List ParamState -> List MinGruFrame ->
   Double -> Double -> Bool -> Nat -> a) -> a
withModel (MkModel ps frames lp qOld hasPending action) k =
  k ps frames lp qOld hasPending action

{-# COMPILE AGDA2HS withModel #-}

modelAction : Model -> Nat
modelAction (MkModel _ _ _ _ _ action) = action

{-# COMPILE AGDA2HS modelAction #-}



sigmoidAff : Double -> Double
sigmoidAff x =
  let z = hsExpDouble (0.0 - absAff x)
      denominator = 1.0 + z
  in if x < 0.0 then hsDivDouble z denominator
     else hsDivDouble 1.0 denominator

sigmoidSlopeAff : Double -> Double
sigmoidSlopeAff x =
  let probability = sigmoidAff x
  in probability * (1.0 - probability)

pufferCandidateAff : Double -> Double
pufferCandidateAff x =
  if x < 0.0 then sigmoidAff x else x + 0.5

sigmoidJet : Double -> Double × Double
sigmoidJet x = (sigmoidAff x , sigmoidSlopeAff x)

pufferCandidateJet : Double -> Double × Double
pufferCandidateJet x =
  (pufferCandidateAff x ,
    (if x < 0.0 then sigmoidSlopeAff x else 1.0))

mulCotangentPair : Double -> Double -> Double -> Double × Double
mulCotangentPair dy left right = (dy * right , dy * left)

{-# COMPILE AGDA2HS sigmoidJet #-}
{-# COMPILE AGDA2HS pufferCandidateJet #-}
{-# COMPILE AGDA2HS mulCotangentPair #-}

-- Kelly's canonical full-Kelly log-wealth utility. The admissible domain is
-- 1 + fR > 0. No clipping or finite bankruptcy sentinel is applied.
kellyFraction : Double
kellyFraction = 1.0

{-# COMPILE AGDA2HS kellyFraction #-}

kellyGrossWealth : Double -> Double
kellyGrossWealth simpleReturn = 1.0 + kellyFraction * simpleReturn

kellyReturnAdmissible : Double -> Bool
kellyReturnAdmissible simpleReturn = kellyGrossWealth simpleReturn > 0.0

kellyLogGrowth : Double -> Double
kellyLogGrowth simpleReturn =
  hsLogDouble (kellyGrossWealth simpleReturn)

kellyLogGrowthLoss : Double -> Double
kellyLogGrowthLoss simpleReturn = 0.0 - kellyLogGrowth simpleReturn

{-# COMPILE AGDA2HS sigmoidAff #-}
{-# COMPILE AGDA2HS sigmoidSlopeAff #-}
{-# COMPILE AGDA2HS pufferCandidateAff #-}
{-# COMPILE AGDA2HS kellyGrossWealth #-}
{-# COMPILE AGDA2HS kellyReturnAdmissible #-}
{-# COMPILE AGDA2HS kellyLogGrowth #-}
{-# COMPILE AGDA2HS kellyLogGrowthLoss #-}

-- Marsaglia's polar method. Every counter and block index is Nat.
normalPolarAttempt :
  List Nat -> Int -> Int -> Nat -> Nat -> Nat -> Nat -> Nat -> Double × Double
normalPolarAttempt [] _ _ _ _ _ _ _ = (0.0 , 0.0)
normalPolarAttempt (_ ∷ fuel) key0 key1 episode stepIndex site baseBlock attempt =
  withPair
    (philoxFirstTwoCentered key0 key1 episode stepIndex site (baseBlock + attempt))
    (λ u v ->
      let radius = u * u + v * v
      in if radius <= 0.0 || radius >= 1.0
           then normalPolarAttempt fuel key0 key1 episode stepIndex site
                  baseBlock (suc attempt)
           else
             let factor =
                   hsSqrtDouble
                     (hsDivDouble (0.0 - 2.0 * hsLogDouble radius) radius)
             in (u * factor , v * factor))

normalMarsagliaPolarPair :
  Int -> Int -> Nat -> Nat -> Nat -> Nat -> Double × Double
normalMarsagliaPolarPair key0 key1 episode stepIndex site pairIndex =
  normalPolarAttempt (natTokens 64) key0 key1 episode stepIndex site
    (pairIndex * 64) 0

normalMarsagliaPolar :
  Int -> Int -> Nat -> Nat -> Nat -> Nat -> Double
normalMarsagliaPolar key0 key1 episode stepIndex site sampleIndex =
  let pairIndex = word32Half sampleIndex
      useSecond = word32Odd sampleIndex
  in withPair
       (normalMarsagliaPolarPair key0 key1 episode stepIndex site pairIndex)
       (λ first second -> if useSecond then second else first)

signedSqrtNormal : Double -> Double
signedSqrtNormal x = signAff x * hsSqrtDouble (absAff x)

factorizedNoisePair :
  Int -> Int -> Nat -> Nat -> Nat -> Nat -> Nat -> Bool -> Double
factorizedNoisePair key0 key1 episode stepIndex site inputBlock outputBlock anti =
  let rawWeight =
        signedSqrtNormal
          (normalMarsagliaPolar key0 key1 episode stepIndex site inputBlock) *
        signedSqrtNormal
          (normalMarsagliaPolar key0 key1 episode stepIndex site outputBlock)
  in if anti then 0.0 - rawWeight else rawWeight

factorizedBiasNoise :
  Int -> Int -> Nat -> Nat -> Nat -> Nat -> Bool -> Double
factorizedBiasNoise key0 key1 episode stepIndex site outputBlock anti =
  let outputNoise =
        signedSqrtNormal
          (normalMarsagliaPolar key0 key1 episode stepIndex site outputBlock)
  in if anti then 0.0 - outputNoise else outputNoise

actionNoiseList :
  Int -> Int -> Nat -> Nat -> Nat -> Nat -> List Nat -> Double ->
  Bool -> List Double
actionNoiseList key0 key1 episode stepIndex site index [] inputNoise anti = []
actionNoiseList key0 key1 episode stepIndex site index (_ ∷ count) inputNoise anti =
  let outputNoise =
        signedSqrtNormal
          (normalMarsagliaPolar key0 key1 episode stepIndex site (suc index))
      rawWeight = inputNoise * outputNoise
      weightNoise = if anti then 0.0 - rawWeight else rawWeight
      biasNoise = if anti then 0.0 - outputNoise else outputNoise
  in weightNoise ∷ biasNoise ∷
     actionNoiseList key0 key1 episode stepIndex site
       (suc index) count inputNoise anti

modelNoiseVector :
  Int -> Int -> Nat -> Nat -> Nat -> Nat -> Bool -> List Double
modelNoiseVector key0 key1 episode stepIndex site actionCount anti =
  let encOut = signedSqrtNormal
        (normalMarsagliaPolar key0 key1 episode stepIndex (suc site) 2)
      enc0In = signedSqrtNormal
        (normalMarsagliaPolar key0 key1 episode stepIndex (suc site) 0)
      enc1In = signedSqrtNormal
        (normalMarsagliaPolar key0 key1 episode stepIndex (suc site) 1)
      encBias = if anti then 0.0 - encOut else encOut
      candidateW = factorizedNoisePair key0 key1 episode stepIndex (site + 2) 0 1 anti
      candidateB = factorizedBiasNoise key0 key1 episode stepIndex (site + 2) 1 anti
      gateW = factorizedNoisePair key0 key1 episode stepIndex (site + 3) 0 1 anti
      gateB = factorizedBiasNoise key0 key1 episode stepIndex (site + 3) 1 anti
      highwayW = factorizedNoisePair key0 key1 episode stepIndex (site + 4) 0 1 anti
      highwayB = factorizedBiasNoise key0 key1 episode stepIndex (site + 4) 1 anti
      encW0Raw = enc0In * encOut
      encW1Raw = enc1In * encOut
      encW0 = if anti then 0.0 - encW0Raw else encW0Raw
      encW1 = if anti then 0.0 - encW1Raw else encW1Raw
      actionInput = signedSqrtNormal
        (normalMarsagliaPolar key0 key1 episode stepIndex (site + 5) 0)
      actions = actionNoiseList key0 key1 episode stepIndex (site + 5)
                  0 (natTokens actionCount) actionInput anti
  in encW0 ∷ encW1 ∷ encBias ∷
     candidateW ∷ candidateB ∷ gateW ∷ gateB ∷
     highwayW ∷ highwayB ∷ actions

optimizerNoiseList :
  Int -> Int -> Nat -> Nat -> Nat -> Bool -> Nat -> List Double
optimizerNoiseList key0 key1 episode stepIndex site anti count =
  reverse (snd (foldl' addNoise (0 , []) (enumFromTo 1 count)))
  where
    addNoise : Nat × List Double -> Nat -> Nat × List Double
    addNoise (index , values) _ =
      let uniform = philoxFirstCentered key0 key1 episode stepIndex site index
          noise = if anti then 0.0 - uniform else uniform
      in (suc index , noise ∷ values)

uniformForPolicy :
  Int -> Int -> Nat -> Nat -> Nat -> Bool -> Double
uniformForPolicy key0 key1 episode stepIndex site anti =
  let raw = philoxFirstUnit key0 key1 episode stepIndex (site + 99) 0
  in if anti then 1.0 - raw else raw

{-# COMPILE AGDA2HS normalPolarAttempt #-}
{-# COMPILE AGDA2HS normalMarsagliaPolarPair #-}
{-# COMPILE AGDA2HS normalMarsagliaPolar #-}
{-# COMPILE AGDA2HS signedSqrtNormal #-}
{-# COMPILE AGDA2HS factorizedNoisePair #-}
{-# COMPILE AGDA2HS factorizedBiasNoise #-}
{-# COMPILE AGDA2HS actionNoiseList #-}
{-# COMPILE AGDA2HS modelNoiseVector #-}
{-# COMPILE AGDA2HS optimizerNoiseList #-}
{-# COMPILE AGDA2HS uniformForPolicy #-}



data CotIndex : Set where
  CotIndexZero : CotIndex
  CotIndexSuc : CotIndex -> CotIndex

{-# COMPILE AGDA2HS CotIndex #-}

cotIndexOfNat : Nat -> CotIndex
cotIndexOfNat n =
  foldl' (λ index _ -> CotIndexSuc index) CotIndexZero (enumFromTo 1 n)

{-# COMPILE AGDA2HS cotIndexOfNat #-}

data CotExpr : Set where
  CotConst : Double -> CotExpr
  CotVar : CotIndex -> Double -> CotExpr
  CotAdd : CotExpr -> CotExpr -> CotExpr
  CotNeg : CotExpr -> CotExpr
  CotMul : CotExpr -> CotExpr -> CotExpr
  CotSigmoid : CotExpr -> CotExpr
  CotPufferCandidate : CotExpr -> CotExpr

{-# COMPILE AGDA2HS CotExpr #-}

data CotTape : Set where
  TapeConst : CotTape
  TapeVar : CotIndex -> CotTape
  TapeAdd : CotTape -> CotTape -> CotTape
  TapeNeg : CotTape -> CotTape
  TapeMul : CotTape -> CotTape -> Double -> Double -> CotTape
  TapeSigmoid : CotTape -> Double -> CotTape
  TapePufferCandidate : CotTape -> Double -> CotTape

{-# COMPILE AGDA2HS CotTape #-}

data CotFuel : Set where
  CotFuelZero : CotFuel
  CotFuelSuc : CotFuel -> CotFuel

{-# COMPILE AGDA2HS CotFuel #-}

cotFuelAdd : CotFuel -> CotFuel -> CotFuel
cotFuelAdd CotFuelZero b = b
cotFuelAdd (CotFuelSuc a) b = CotFuelSuc (cotFuelAdd a b)

{-# COMPILE AGDA2HS cotFuelAdd #-}

data CotTapeResult : Set where
  MkCotTapeResult : CotTape -> CotFuel -> Double -> CotTapeResult

{-# COMPILE AGDA2HS CotTapeResult #-}

withCotTapeResult :
  ∀ {a : Set} -> CotTapeResult -> (CotTape -> CotFuel -> Double -> a) -> a
withCotTapeResult (MkCotTapeResult tape fuel value) k = k tape fuel value

{-# COMPILE AGDA2HS withCotTapeResult #-}

cotTape : CotExpr -> CotTapeResult
cotTape (CotConst value) =
  MkCotTapeResult TapeConst (CotFuelSuc CotFuelZero) value
cotTape (CotVar index value) =
  MkCotTapeResult (TapeVar index) (CotFuelSuc CotFuelZero) value
cotTape (CotAdd left right) =
  withCotTapeResult (cotTape left) (λ l lf lv ->
    withCotTapeResult (cotTape right) (λ r rf rv ->
      MkCotTapeResult (TapeAdd l r) (CotFuelSuc (cotFuelAdd lf rf)) (lv + rv)))
cotTape (CotNeg expr) =
  withCotTapeResult (cotTape expr) (λ tape fuel value ->
    MkCotTapeResult (TapeNeg tape) (CotFuelSuc fuel) (0.0 - value))
cotTape (CotMul left right) =
  withCotTapeResult (cotTape left) (λ l lf lv ->
    withCotTapeResult (cotTape right) (λ r rf rv ->
      MkCotTapeResult (TapeMul l r lv rv)
        (CotFuelSuc (cotFuelAdd lf rf)) (lv * rv)))
cotTape (CotSigmoid expr) =
  withCotTapeResult (cotTape expr) (λ tape fuel value ->
    withPair (sigmoidJet value) (λ probability slope ->
      MkCotTapeResult (TapeSigmoid tape slope)
        (CotFuelSuc fuel) probability))
cotTape (CotPufferCandidate expr) =
  withCotTapeResult (cotTape expr) (λ tape fuel value ->
    withPair (pufferCandidateJet value) (λ candidate slope ->
      MkCotTapeResult (TapePufferCandidate tape slope)
        (CotFuelSuc fuel) candidate))

{-# COMPILE AGDA2HS cotTape #-}

cotZeros : List Double -> List Double
cotZeros [] = []
cotZeros (_ ∷ xs) = 0.0 ∷ cotZeros xs

{-# COMPILE AGDA2HS cotZeros #-}

cotangentAccumulate : CotIndex -> Double -> List Double -> List Double
cotangentAccumulate _ _ [] = []
cotangentAccumulate CotIndexZero dy (x ∷ xs) = (x + dy) ∷ xs
cotangentAccumulate (CotIndexSuc index) dy (x ∷ xs) =
  x ∷ cotangentAccumulate index dy xs

{-# COMPILE AGDA2HS cotangentAccumulate #-}

-- Cotangent scalar arena: each Double is inserted once and addressed by Nat.
-- Add fan-out shares the arena index; multiplication inserts two distinct
-- cotangents, then sends only their Nat handles to downstream work items.
cotangentWorklist :
  CotFuel -> List Double -> List Double ->
  List (CotTape × Nat) -> List Double
cotangentWorklist CotFuelZero acc _ _ = acc
cotangentWorklist (CotFuelSuc _) acc _ [] = acc
cotangentWorklist (CotFuelSuc fuel) acc arena
  ((TapeConst , _) ∷ work) =
    cotangentWorklist fuel acc arena work
cotangentWorklist (CotFuelSuc fuel) acc arena
  ((TapeVar index , ref) ∷ work) =
    cotangentWorklist fuel
      (cotangentAccumulate index (listAtDouble ref 0.0 arena) acc)
      arena work
cotangentWorklist (CotFuelSuc fuel) acc arena
  ((TapeAdd left right , ref) ∷ work) =
    split2 dupNat ref (λ leftRef rightRef ->
      cotangentWorklist fuel acc arena
        ((left , leftRef) ∷ (right , rightRef) ∷ work))
cotangentWorklist (CotFuelSuc fuel) acc arena
  ((TapeNeg child , ref) ∷ work) =
    let value = 0.0 - listAtDouble ref 0.0 arena
        nextRef = lengthNat arena
    in cotangentWorklist fuel acc (appendList arena (value ∷ []))
         ((child , nextRef) ∷ work)
cotangentWorklist (CotFuelSuc fuel) acc arena
  ((TapeMul left right lv rv , ref) ∷ work) =
    withPair
      (mulCotangentPair (listAtDouble ref 0.0 arena) lv rv)
      (λ leftCot rightCot ->
        let leftRef = lengthNat arena
            rightRef = suc leftRef
            nextArena = appendList arena (leftCot ∷ rightCot ∷ [])
        in cotangentWorklist fuel acc nextArena
             ((left , leftRef) ∷ (right , rightRef) ∷ work))
cotangentWorklist (CotFuelSuc fuel) acc arena
  ((TapeSigmoid child slope , ref) ∷ work) =
    let value = listAtDouble ref 0.0 arena * slope
        nextRef = lengthNat arena
    in cotangentWorklist fuel acc (appendList arena (value ∷ []))
         ((child , nextRef) ∷ work)
cotangentWorklist (CotFuelSuc fuel) acc arena
  ((TapePufferCandidate child slope , ref) ∷ work) =
    let value = listAtDouble ref 0.0 arena * slope
        nextRef = lengthNat arena
    in cotangentWorklist fuel acc (appendList arena (value ∷ []))
         ((child , nextRef) ∷ work)

{-# COMPILE AGDA2HS cotangentWorklist #-}

iterativeCotangents : CotExpr -> List Double -> Double -> List Double
iterativeCotangents expression zeroShape seed =
  withCotTapeResult (cotTape expression) (λ tape fuel _ ->
    cotangentWorklist fuel (cotZeros zeroShape) (seed ∷ [])
      ((tape , zero) ∷ []))

{-# COMPILE AGDA2HS iterativeCotangents #-}



paramWeights : List ParamState -> List Double
paramWeights [] = []
paramWeights (mu ∷ sigma ∷ rest) =
  withParam mu (λ wMu _ _ ->
    withParam sigma (λ wSigma _ _ -> wMu ∷ wSigma ∷ paramWeights rest))
paramWeights _ = []

{-# COMPILE AGDA2HS paramWeights #-}

cotIndexAtParam : Nat -> CotIndex
cotIndexAtParam n = cotIndexOfNat n

{-# COMPILE AGDA2HS cotIndexAtParam #-}

cotParamValue : Nat -> List ParamState -> Double
cotParamValue index params =
  listAtDouble index 0.0 (paramWeights params)

{-# COMPILE AGDA2HS cotParamValue #-}

cotNoisyWeight : Nat -> Double -> List ParamState -> CotExpr
cotNoisyWeight index noise params =
  let muIndex = index * 2
      sigmaIndex = muIndex + 1
      muValue = cotParamValue muIndex params
      sigmaValue = cotParamValue sigmaIndex params
  in CotAdd
       (CotVar (cotIndexAtParam muIndex) muValue)
       (CotMul (CotVar (cotIndexAtParam sigmaIndex) sigmaValue)
         (CotConst noise))

{-# COMPILE AGDA2HS cotNoisyWeight #-}

cotFrameNoise : Nat -> List Double -> Double
cotFrameNoise index noise = listAtDouble index 0.0 noise

{-# COMPILE AGDA2HS cotFrameNoise #-}

cotEncoderExpr :
  List ParamState -> MinGruFrame -> CotExpr
cotEncoderExpr params frame =
  withMinGruFrame frame (λ x0 x1 noise ->
    CotAdd
      (CotAdd
        (CotMul (cotNoisyWeight 0 (cotFrameNoise 0 noise) params)
          (CotConst x0))
        (CotMul (cotNoisyWeight 1 (cotFrameNoise 1 noise) params)
          (CotConst x1)))
      (cotNoisyWeight 2 (cotFrameNoise 2 noise) params))

{-# COMPILE AGDA2HS cotEncoderExpr #-}

cotMinGruStateStepExpr :
  List ParamState -> MinGruFrame -> CotExpr -> CotExpr
cotMinGruStateStepExpr params frame previous =
  withMinGruFrame frame (λ _ _ noise ->
    let encoded = cotEncoderExpr params frame
        candidate =
          CotPufferCandidate
            (CotAdd
              (CotMul
                (cotNoisyWeight 3 (cotFrameNoise 3 noise) params) encoded)
              (cotNoisyWeight 4 (cotFrameNoise 4 noise) params))
        gate =
          CotSigmoid
            (CotAdd
              (CotMul
                (cotNoisyWeight 5 (cotFrameNoise 5 noise) params) encoded)
              (cotNoisyWeight 6 (cotFrameNoise 6 noise) params))
    in CotAdd previous
         (CotMul gate (CotAdd candidate (CotNeg previous))))

{-# COMPILE AGDA2HS cotMinGruStateStepExpr #-}

minGruSequenceStateFrom :
  List ParamState -> CotExpr -> List MinGruFrame -> CotExpr
minGruSequenceStateFrom _ state [] = state
minGruSequenceStateFrom params state (frame ∷ frames) =
  minGruSequenceStateFrom params
    (cotMinGruStateStepExpr params frame state) frames

{-# COMPILE AGDA2HS minGruSequenceStateFrom #-}

minGruSequenceStateExpr :
  List ParamState -> List MinGruFrame -> CotExpr
minGruSequenceStateExpr params frames =
  minGruSequenceStateFrom params (CotConst 0.0) frames

splitLastMinGruFrame :
  List MinGruFrame -> List MinGruFrame × MinGruFrame
splitLastMinGruFrame [] = ([] , MkMinGruFrame 0.0 0.0 [])
splitLastMinGruFrame (frame ∷ []) = ([] , frame)
splitLastMinGruFrame (frame ∷ frames) =
  withPair (splitLastMinGruFrame frames) (λ prefix last ->
    (frame ∷ prefix , last))

{-# COMPILE AGDA2HS splitLastMinGruFrame #-}

minGruSequenceOutputExpr :
  List ParamState -> List MinGruFrame -> CotExpr
minGruSequenceOutputExpr params frames =
  withPair (splitLastMinGruFrame frames) (λ prefix last ->
    withMinGruFrame last (λ _ _ noise ->
      let previous = minGruSequenceStateExpr params prefix
          encoded = cotEncoderExpr params last
          candidate =
            CotPufferCandidate
              (CotAdd
                (CotMul
                  (cotNoisyWeight 3 (cotFrameNoise 3 noise) params) encoded)
                (cotNoisyWeight 4 (cotFrameNoise 4 noise) params))
          gate =
            CotSigmoid
              (CotAdd
                (CotMul
                  (cotNoisyWeight 5 (cotFrameNoise 5 noise) params) encoded)
                (cotNoisyWeight 6 (cotFrameNoise 6 noise) params))
          nextState =
            CotAdd previous
              (CotMul gate (CotAdd candidate (CotNeg previous)))
          highway =
            CotSigmoid
              (CotAdd
                (CotMul
                  (cotNoisyWeight 7 (cotFrameNoise 7 noise) params) encoded)
                (cotNoisyWeight 8 (cotFrameNoise 8 noise) params))
      in CotAdd
           (CotMul highway nextState)
           (CotMul (CotAdd (CotConst 1.0) (CotNeg highway)) encoded)))

minGruSequenceQExpr :
  List ParamState -> List MinGruFrame -> Nat -> CotExpr
minGruSequenceQExpr params frames action =
  withPair (splitLastMinGruFrame frames) (λ _ last ->
    withMinGruFrame last (λ _ _ noise ->
      CotAdd
        (CotMul
          (cotNoisyWeight (9 + 2 * action)
            (cotFrameNoise (9 + 2 * action) noise) params)
          (minGruSequenceOutputExpr params frames))
        (cotNoisyWeight (10 + 2 * action)
          (cotFrameNoise (10 + 2 * action) noise) params)))

evalCotExpr : CotExpr -> Double
evalCotExpr expression =
  withCotTapeResult (cotTape expression) (λ _ _ value -> value)

{-# COMPILE AGDA2HS evalCotExpr #-}

minGruSequenceQValue :
  List ParamState -> List MinGruFrame -> Nat -> Double
minGruSequenceQValue params frames action =
  evalCotExpr (minGruSequenceQExpr params frames action)

minGruSequenceQValues :
  List ParamState -> List MinGruFrame -> Nat -> List Nat -> List Double
minGruSequenceQValues params frames action [] = []
minGruSequenceQValues params frames action (_ ∷ count) =
  minGruSequenceQValue params frames action ∷
    minGruSequenceQValues params frames (suc action) count

minGruSequenceCotangents :
  List ParamState -> List MinGruFrame -> Nat -> List Double
minGruSequenceCotangents params frames action =
  iterativeCotangents
    (minGruSequenceQExpr params frames action)
    (listZerosDouble (lengthNat params))
    1.0

{-# COMPILE AGDA2HS minGruSequenceStateExpr #-}
{-# COMPILE AGDA2HS minGruSequenceOutputExpr #-}
{-# COMPILE AGDA2HS minGruSequenceQExpr #-}
{-# COMPILE AGDA2HS minGruSequenceQValue #-}
{-# COMPILE AGDA2HS minGruSequenceQValues #-}
{-# COMPILE AGDA2HS minGruSequenceCotangents #-}



data SparseAction : Set where
  MkSparseAction : Nat -> Double -> Double -> SparseAction

{-# COMPILE AGDA2HS SparseAction #-}

withSparseAction :
  ∀ {a : Set} -> SparseAction -> (Nat -> Double -> Double -> a) -> a
withSparseAction (MkSparseAction action score probability) k =
  k action score probability

{-# COMPILE AGDA2HS withSparseAction #-}

sortInsertDesc : Double -> List Double -> List Double
sortInsertDesc value [] = value ∷ []
sortInsertDesc value (x ∷ xs) =
  if x < value then value ∷ x ∷ xs else x ∷ sortInsertDesc value xs

sortDescDouble : List Double -> List Double
sortDescDouble [] = []
sortDescDouble (x ∷ xs) = sortInsertDesc x (sortDescDouble xs)

sparseThresholdDesc : Double -> Nat -> List Double -> Double
sparseThresholdDesc total support [] =
  if natLeBool 1 support then
    hsDivDouble (total - 1.0) (primNatToFloat support)
  else 0.0
sparseThresholdDesc total support (x ∷ xs) =
  let candidate =
        hsDivDouble (total + x - 1.0) (primNatToFloat (suc support))
  in if x > candidate
       then sparseThresholdDesc (total + x) (suc support) xs
       else if natLeBool 1 support then
              hsDivDouble (total - 1.0) (primNatToFloat support)
            else 0.0

{-# COMPILE AGDA2HS sparseThresholdDesc #-}

sparseRawProbs : Double -> List Double -> List Double
sparseRawProbs _ [] = []
sparseRawProbs tau (q ∷ qs) =
  maxDouble 0.0 (q - tau) ∷ sparseRawProbs tau qs

{-# COMPILE AGDA2HS sparseRawProbs #-}

scaleSparseProbs : Double -> List Double -> List Double
scaleSparseProbs _ [] = []
scaleSparseProbs total (p ∷ ps) =
  hsDivDouble p total ∷ scaleSparseProbs total ps

{-# COMPILE AGDA2HS scaleSparseProbs #-}

addSparseResidual : Double -> List Double -> List Double
addSparseResidual _ [] = []
addSparseResidual residual (p ∷ ps) =
  if p > 0.0 then (p + residual) ∷ ps
  else p ∷ addSparseResidual residual ps

{-# COMPILE AGDA2HS addSparseResidual #-}

normalizeSparseProbs : List Double -> List Double
normalizeSparseProbs [] = []
normalizeSparseProbs (first ∷ rest) =
  let raw = first ∷ rest
      total = first + listSumDouble rest
  in if total <= 0.0 then 1.0 ∷ listZerosDouble (lengthNat rest)
     else
       let scaled = scaleSparseProbs total raw
           residual = 1.0 - listSumDouble scaled
       in addSparseResidual residual scaled

{-# COMPILE AGDA2HS normalizeSparseProbs #-}

sparsemaxProbsAff : List Double -> List Double
sparsemaxProbsAff [] = []
sparsemaxProbsAff scores =
  let sorted = sortDescDouble scores
      threshold = sparseThresholdDesc 0.0 0 sorted
  in normalizeSparseProbs (sparseRawProbs threshold scores)

{-# COMPILE AGDA2HS sortInsertDesc #-}
{-# COMPILE AGDA2HS sortDescDouble #-}
{-# COMPILE AGDA2HS sparsemaxProbsAff #-}

sampleSparseGo :
  List Double -> List Double -> Nat -> Double -> Double ->
  Double -> Double -> SparseAction
sampleSparseGo [] [] action _ _ lastScore lastProb =
  MkSparseAction action lastScore lastProb
sampleSparseGo (score ∷ scores) (prob ∷ probs)
  action uniform cumulative lastScore lastProb =
  let nextCumulative = cumulative + prob
  in if uniform < nextCumulative then MkSparseAction action score prob
     else sampleSparseGo scores probs (action + 1)
            uniform nextCumulative score prob
sampleSparseGo _ _ action _ _ lastScore lastProb =
  MkSparseAction action lastScore lastProb

{-# COMPILE AGDA2HS sampleSparseGo #-}

sampleSparsemaxAff :
  Double -> List Double -> List Double -> SparseAction
sampleSparsemaxAff uniform scores probabilities =
  sampleSparseGo scores probabilities 0 uniform 0.0 0.0 0.0

{-# COMPILE AGDA2HS sampleSparsemaxAff #-}

paramPairCount : List ParamState -> Nat
paramPairCount [] = zero
paramPairCount (_ ∷ _ ∷ rest) = suc (paramPairCount rest)
paramPairCount _ = zero

{-# COMPILE AGDA2HS paramPairCount #-}

scaleSparseScores : Double -> List Double -> List Double
scaleSparseScores _ [] = []
scaleSparseScores tau (q ∷ qs) =
  hsDivDouble q tau ∷ scaleSparseScores tau qs

{-# COMPILE AGDA2HS scaleSparseScores #-}

sparseExpectedActionValue : List Double -> List Double -> Double
sparseExpectedActionValue [] _ = 0.0
sparseExpectedActionValue _ [] = 0.0
sparseExpectedActionValue (q ∷ qs) (probability ∷ probabilities) =
  q * probability + sparseExpectedActionValue qs probabilities

{-# COMPILE AGDA2HS sparseExpectedActionValue #-}

initialParamStates : List Double -> List Double -> List ParamState
initialParamStates [] [] = []
initialParamStates (mean ∷ means) (sigma ∷ sigmas) =
  MkParam mean 0.0 0.0 ∷ MkParam sigma 0.0 0.0 ∷
  initialParamStates means sigmas
initialParamStates _ _ = []




{-# COMPILE AGDA2HS initialParamStates #-}

-- A single pass computes exact quotient and remainder by twenty.
divMod20 : Nat -> Nat × Nat
divMod20 n = foldl advance (zero , zero) (natTokens n)
  where
    advance : Nat × Nat -> Nat -> Nat × Nat
    advance (quotient , remainder) _ =
      if remainder == 19
        then (quotient + 1 , zero)
        else (quotient , remainder + 1)

{-# COMPILE AGDA2HS divMod20 #-}

data SparseMask : Set where
  sparseMaskNil : SparseMask
  sparseMaskDrop : SparseMask -> SparseMask
  sparseMaskKeep : SparseMask -> SparseMask

{-# COMPILE AGDA2HS SparseMask #-}

sparseMaskBits : SparseMask -> List Bool
sparseMaskBits sparseMaskNil = []
sparseMaskBits (sparseMaskDrop mask) = False ∷ sparseMaskBits mask
sparseMaskBits (sparseMaskKeep mask) = True ∷ sparseMaskBits mask

{-# COMPILE AGDA2HS sparseMaskBits #-}

sparseMaskSlots : SparseMask -> Nat
sparseMaskSlots sparseMaskNil = zero
sparseMaskSlots (sparseMaskDrop mask) = suc (sparseMaskSlots mask)
sparseMaskSlots (sparseMaskKeep mask) = suc (sparseMaskSlots mask)

{-# COMPILE AGDA2HS sparseMaskSlots #-}

sparseMaskRetained : SparseMask -> Nat
sparseMaskRetained sparseMaskNil = zero
sparseMaskRetained (sparseMaskDrop mask) = sparseMaskRetained mask
sparseMaskRetained (sparseMaskKeep mask) = suc (sparseMaskRetained mask)

{-# COMPILE AGDA2HS sparseMaskRetained #-}

@0 sparseMaskBitCount : List Bool -> Nat
sparseMaskBitCount [] = zero
sparseMaskBitCount (False ∷ bits) = sparseMaskBitCount bits
sparseMaskBitCount (True ∷ bits) = suc (sparseMaskBitCount bits)

@0 sparseMaskLength :
  (mask : SparseMask) ->
  lengthNat (sparseMaskBits mask) ≡ sparseMaskSlots mask
sparseMaskLength sparseMaskNil = refl
sparseMaskLength (sparseMaskDrop mask)
  rewrite sparseMaskLength mask = refl
sparseMaskLength (sparseMaskKeep mask)
  rewrite sparseMaskLength mask = refl

@0 sparseMaskCardinality :
  (mask : SparseMask) ->
  sparseMaskBitCount (sparseMaskBits mask) ≡ sparseMaskRetained mask
sparseMaskCardinality sparseMaskNil = refl
sparseMaskCardinality (sparseMaskDrop mask) = sparseMaskCardinality mask
sparseMaskCardinality (sparseMaskKeep mask)
  rewrite sparseMaskCardinality mask = refl

data SparseMaskResult : Set where
  sparseMaskReady : SparseMask -> SparseMaskResult
  sparseMaskUnavailable : SparseMaskResult

{-# COMPILE AGDA2HS SparseMaskResult #-}

sparseMaskDropResult : SparseMaskResult -> SparseMaskResult
sparseMaskDropResult (sparseMaskReady mask) =
  sparseMaskReady (sparseMaskDrop mask)
sparseMaskDropResult sparseMaskUnavailable = sparseMaskUnavailable

sparseMaskKeepResult : SparseMaskResult -> SparseMaskResult
sparseMaskKeepResult (sparseMaskReady mask) =
  sparseMaskReady (sparseMaskKeep mask)
sparseMaskKeepResult sparseMaskUnavailable = sparseMaskUnavailable

{-# COMPILE AGDA2HS sparseMaskDropResult #-}
{-# COMPILE AGDA2HS sparseMaskKeepResult #-}

sparseMaskKeepNext : Int -> Nat -> Nat -> Nat -> Nat -> Bool
sparseMaskKeepNext seed layer index slots selected =
  let randomUnit =
        philoxFirstUnit seed (seed + 2654435769) layer zero zero index
      threshold =
        hsDivDouble (primNatToFloat selected) (primNatToFloat slots)
  in randomUnit < threshold

{-# COMPILE AGDA2HS sparseMaskKeepNext #-}

sparseMaskBuild :
  ∀ {A : Set} ->
  Int -> Nat -> Nat -> (slots : List A) -> (selected : List Nat) ->
  SparseMaskResult
sparseMaskBuild seed layer index [] [] =
  sparseMaskReady sparseMaskNil
sparseMaskBuild _ _ _ [] (_ ∷ _) =
  sparseMaskUnavailable
sparseMaskBuild seed layer index (_ ∷ slots) [] =
  sparseMaskDropResult
    (sparseMaskBuild seed layer (index + 1) slots [])
sparseMaskBuild seed layer index (_ ∷ slots) (_ ∷ selected) =
  if sparseMaskKeepNext seed layer index
       (suc (lengthNat slots)) (suc (lengthNat selected))
  then
    sparseMaskKeepResult
      (sparseMaskBuild seed layer (index + 1) slots selected)
  else
    sparseMaskDropResult
      (sparseMaskBuild seed layer (index + 1) slots (zero ∷ selected))

{-# COMPILE AGDA2HS sparseMaskBuild #-}

data SparseNetworkMask : Set where
  mkSparseNetworkMask :
    SparseMask ->
    SparseMask ->
    SparseMask ->
    SparseMask ->
    SparseMask ->
    SparseNetworkMask

{-# COMPILE AGDA2HS SparseNetworkMask #-}

data SparseNetworkMaskResult : Set where
  sparseNetworkMaskReady : SparseNetworkMask -> SparseNetworkMaskResult
  sparseNetworkMaskUnavailable : SparseNetworkMaskResult

{-# COMPILE AGDA2HS SparseNetworkMaskResult #-}

sparseNetworkMaskCombine :
  SparseMaskResult ->
  SparseMaskResult ->
  SparseMaskResult ->
  SparseMaskResult ->
  SparseMaskResult ->
  SparseNetworkMaskResult
sparseNetworkMaskCombine
  (sparseMaskReady encoderMask)
  (sparseMaskReady candidateMask)
  (sparseMaskReady updateMask)
  (sparseMaskReady highwayMask)
  (sparseMaskReady actionMask) =
    sparseNetworkMaskReady
      (mkSparseNetworkMask
        encoderMask candidateMask updateMask highwayMask actionMask)
sparseNetworkMaskCombine _ _ _ _ _ = sparseNetworkMaskUnavailable

{-# COMPILE AGDA2HS sparseNetworkMaskCombine #-}

sparseNetworkMaskBuild :
  Int -> (actions : List Double) -> (actionRetained : List Nat) ->
  SparseNetworkMaskResult
sparseNetworkMaskBuild seed actions actionRetained =
  sparseNetworkMaskCombine
    (sparseMaskBuild seed 0 0
      (zero ∷ suc zero ∷ []) (zero ∷ []))
    (sparseMaskBuild seed 1 0
      (zero ∷ []) (zero ∷ []))
    (sparseMaskBuild seed 2 0
      (zero ∷ []) (zero ∷ []))
    (sparseMaskBuild seed 3 0
      (zero ∷ []) (zero ∷ []))
    (sparseMaskBuild seed 4 0 actions actionRetained)

{-# COMPILE AGDA2HS sparseNetworkMaskBuild #-}

appendMaskBits : List Bool -> List Bool -> List Bool
appendMaskBits [] right = right
appendMaskBits (bit ∷ left) right =
  bit ∷ appendMaskBits left right

{-# COMPILE AGDA2HS appendMaskBits #-}

sparseNetworkWeightBits : SparseNetworkMask -> List Bool
sparseNetworkWeightBits
  (mkSparseNetworkMask encoderMask candidateMask updateMask
    highwayMask actionMask) =
      appendMaskBits
        (sparseMaskBits encoderMask)
        (appendMaskBits
          (sparseMaskBits candidateMask)
          (appendMaskBits
            (sparseMaskBits updateMask)
            (appendMaskBits
              (sparseMaskBits highwayMask)
              (sparseMaskBits actionMask))))

{-# COMPILE AGDA2HS sparseNetworkWeightBits #-}

sparseNetworkActionSlots : SparseNetworkMask -> Nat
sparseNetworkActionSlots
  (mkSparseNetworkMask _ _ _ _ actionMask) =
    sparseMaskSlots actionMask

{-# COMPILE AGDA2HS sparseNetworkActionSlots #-}

sparseNetworkSlots : SparseNetworkMask -> Nat
sparseNetworkSlots
  (mkSparseNetworkMask encoderMask candidateMask updateMask
    highwayMask actionMask) =
      sparseMaskSlots encoderMask +
      (sparseMaskSlots candidateMask +
       (sparseMaskSlots updateMask +
        (sparseMaskSlots highwayMask + sparseMaskSlots actionMask)))

{-# COMPILE AGDA2HS sparseNetworkSlots #-}

sparseNetworkRetainedCount : SparseNetworkMask -> Nat
sparseNetworkRetainedCount
  (mkSparseNetworkMask encoderMask candidateMask updateMask
    highwayMask actionMask) =
      sparseMaskRetained encoderMask +
      (sparseMaskRetained candidateMask +
       (sparseMaskRetained updateMask +
        (sparseMaskRetained highwayMask + sparseMaskRetained actionMask)))

{-# COMPILE AGDA2HS sparseNetworkRetainedCount #-}

@0 sparseMaskBitCountAppend :
  (left right : List Bool) ->
  sparseMaskBitCount (appendMaskBits left right) ≡
  sparseMaskBitCount left + sparseMaskBitCount right
sparseMaskBitCountAppend [] right = refl
sparseMaskBitCountAppend (False ∷ left) right =
  sparseMaskBitCountAppend left right
sparseMaskBitCountAppend (True ∷ left) right
  rewrite sparseMaskBitCountAppend left right = refl

@0 appendMaskLength :
  (left right : List Bool) ->
  lengthNat (appendMaskBits left right) ≡ lengthNat left + lengthNat right
appendMaskLength [] right = refl
appendMaskLength (bit ∷ left) right
  rewrite appendMaskLength left right = refl

@0 sparseNetworkMaskCardinality :
  (mask : SparseNetworkMask) ->
  sparseMaskBitCount (sparseNetworkWeightBits mask) ≡
  sparseNetworkRetainedCount mask
sparseNetworkMaskCardinality
  (mkSparseNetworkMask encoderMask candidateMask updateMask
    highwayMask actionMask)
  rewrite sparseMaskBitCountAppend
            (sparseMaskBits encoderMask)
            (appendMaskBits
              (sparseMaskBits candidateMask)
              (appendMaskBits
                (sparseMaskBits updateMask)
                (appendMaskBits
                  (sparseMaskBits highwayMask)
                  (sparseMaskBits actionMask))))
          | sparseMaskBitCountAppend
              (sparseMaskBits candidateMask)
              (appendMaskBits
                (sparseMaskBits updateMask)
                (appendMaskBits
                  (sparseMaskBits highwayMask)
                  (sparseMaskBits actionMask)))
          | sparseMaskBitCountAppend
              (sparseMaskBits updateMask)
              (appendMaskBits
                (sparseMaskBits highwayMask)
                (sparseMaskBits actionMask))
          | sparseMaskBitCountAppend
              (sparseMaskBits highwayMask)
              (sparseMaskBits actionMask)
          | sparseMaskCardinality encoderMask
          | sparseMaskCardinality candidateMask
          | sparseMaskCardinality updateMask
          | sparseMaskCardinality highwayMask
          | sparseMaskCardinality actionMask
  = refl

@0 sparseNetworkMaskLength :
  (mask : SparseNetworkMask) ->
  lengthNat (sparseNetworkWeightBits mask) ≡ sparseNetworkSlots mask
sparseNetworkMaskLength
  (mkSparseNetworkMask encoderMask candidateMask updateMask
    highwayMask actionMask)
  rewrite appendMaskLength
            (sparseMaskBits encoderMask)
            (appendMaskBits
              (sparseMaskBits candidateMask)
              (appendMaskBits
                (sparseMaskBits updateMask)
                (appendMaskBits
                  (sparseMaskBits highwayMask)
                  (sparseMaskBits actionMask))))
          | appendMaskLength
              (sparseMaskBits candidateMask)
              (appendMaskBits
                (sparseMaskBits updateMask)
                (appendMaskBits
                  (sparseMaskBits highwayMask)
                  (sparseMaskBits actionMask)))
          | appendMaskLength
              (sparseMaskBits updateMask)
              (appendMaskBits
                (sparseMaskBits highwayMask)
                (sparseMaskBits actionMask)))
          | appendMaskLength
              (sparseMaskBits highwayMask)
              (sparseMaskBits actionMask)
          | sparseMaskLength encoderMask
          | sparseMaskLength candidateMask
          | sparseMaskLength updateMask
          | sparseMaskLength highwayMask
          | sparseMaskLength actionMask
  = refl

sparseActionParameterMask : List Bool -> List Bool
sparseActionParameterMask [] = []
sparseActionParameterMask (bit ∷ bits) =
  bit ∷ False ∷ sparseActionParameterMask bits

{-# COMPILE AGDA2HS sparseActionParameterMask #-}

sparseActionSigmaParameterMask : List Bool -> List Bool
sparseActionSigmaParameterMask [] = []
sparseActionSigmaParameterMask (bit ∷ bits) =
  bit ∷ True ∷ sparseActionSigmaParameterMask bits

{-# COMPILE AGDA2HS sparseActionSigmaParameterMask #-}

sparseNetworkParameterBits : SparseNetworkMask -> List Bool
sparseNetworkParameterBits
  (mkSparseNetworkMask encoderMask candidateMask updateMask
    highwayMask actionMask) =
      appendMaskBits
        (sparseMaskBits encoderMask)
        (False ∷
          appendMaskBits
            (sparseMaskBits candidateMask)
            (False ∷
              appendMaskBits
                (sparseMaskBits updateMask)
                (False ∷
                  appendMaskBits
                    (sparseMaskBits highwayMask)
                    (False ∷
                      sparseActionParameterMask (sparseMaskBits actionMask))))

sparseNetworkSigmaParameterBits : SparseNetworkMask -> List Bool
sparseNetworkSigmaParameterBits
  (mkSparseNetworkMask encoderMask candidateMask updateMask
    highwayMask actionMask) =
      appendMaskBits
        (sparseMaskBits encoderMask)
        (True ∷
          appendMaskBits
            (sparseMaskBits candidateMask)
            (True ∷
              appendMaskBits
                (sparseMaskBits updateMask)
                (True ∷
                  appendMaskBits
                    (sparseMaskBits highwayMask)
                    (True ∷
                      sparseActionSigmaParameterMask (sparseMaskBits actionMask))))

{-# COMPILE AGDA2HS sparseNetworkParameterBits #-}
{-# COMPILE AGDA2HS sparseNetworkSigmaParameterBits #-}

applySparseMask : List Bool -> List Double -> List Double
applySparseMask [] [] = []
applySparseMask (True ∷ masks) (weight ∷ weights) =
  weight ∷ applySparseMask masks weights
applySparseMask (False ∷ masks) (_ ∷ weights) =
  0.0 ∷ applySparseMask masks weights
applySparseMask _ _ = []

{-# COMPILE AGDA2HS applySparseMask #-}

-- LeCun-uniform initialization is evaluated in native Double arithmetic.
uniformInitValue : Int -> Nat -> Nat -> Double
uniformInitValue seed index fanIn =
  let centered =
        philoxFirstCentered seed (seed + 2654435769) zero zero 701 index
      safeFanIn = if natLeBool 1 fanIn then fanIn else 1
      scale =
        hsSqrtDouble (hsDivDouble 3.0 (primNatToFloat safeFanIn))
  in centered * scale

ensureActionWeights : Int -> List Double -> List Double
ensureActionWeights seed [] = uniformInitValue seed 900 1 ∷ []
ensureActionWeights _ xs = xs

actionMeanValues : Int -> Nat -> List Double -> List Double
actionMeanValues _ _ [] = []
actionMeanValues seed index (_ ∷ weights) =
  uniformInitValue seed index 1 ∷
  0.0 ∷
  actionMeanValues seed (index + 2) weights

networkMeanValues : Int -> List Double -> List Double
networkMeanValues seed actions =
  uniformInitValue seed 0 2 ∷
  uniformInitValue seed 1 2 ∷
  0.0 ∷
  uniformInitValue seed 3 1 ∷
  0.0 ∷
  uniformInitValue seed 5 1 ∷
  0.0 ∷
  uniformInitValue seed 7 1 ∷
  0.0 ∷
  actionMeanValues seed 9 actions

actionSigmaValues : Double -> List Nat -> List Double
actionSigmaValues _ [] = []
actionSigmaValues weightSigma (_ ∷ count) =
  weightSigma ∷ weightSigma ∷ actionSigmaValues weightSigma count

networkSigmaValues : Double -> Nat -> List Double
networkSigmaValues stdInit actionCount =
  let encoderSigma = hsDivDouble stdInit (hsSqrtDouble 2.0)
  in encoderSigma ∷ encoderSigma ∷ encoderSigma ∷
     stdInit ∷ stdInit ∷ stdInit ∷ stdInit ∷ stdInit ∷ stdInit ∷
     actionSigmaValues stdInit (natTokens actionCount)

data SparseInitResult : Set where
  sparseInitReady : Model -> SparseInitResult
  sparseInitMaskUnavailable : Nat -> Nat -> SparseInitResult

{-# COMPILE AGDA2HS SparseInitResult #-}

finishSparseInit :
  Hyper -> Int -> (actions : List Double) -> (total retained : Nat) ->
  SparseNetworkMaskResult ->
  SparseInitResult
finishSparseInit _ _ actions total retained sparseNetworkMaskUnavailable =
  sparseInitMaskUnavailable total retained
finishSparseInit h seed actions total retained
  (sparseNetworkMaskReady mask) =
  if sparseNetworkActionSlots mask == lengthNat actions
  then if sparseNetworkSlots mask == total
       then if sparseNetworkRetainedCount mask == retained
            then withHyper h (λ _ _ _ _ _ _ _ noiseScale ->
              let meanMask = sparseNetworkParameterBits mask
                  sigmaMask = sparseNetworkSigmaParameterBits mask
                  means = applySparseMask meanMask (networkMeanValues seed actions)
                  sigmas =
                    applySparseMask sigmaMask
                      (networkSigmaValues noiseScale (lengthNat actions))
                  params = initialParamStates means sigmas
              in sparseInitReady (MkModel params [] 0.0 0.0 False 0))
            else sparseInitMaskUnavailable total retained
       else sparseInitMaskUnavailable total retained
  else sparseInitMaskUnavailable total retained

{-# COMPILE AGDA2HS finishSparseInit #-}

initModel : Hyper -> Int -> List Double -> SparseInitResult
initModel h seed actionWeights =
  let actions = ensureActionWeights seed actionWeights
      actionCount = lengthNat actions
      totalWeights = suc (suc (suc (suc (suc actionCount))))
      exactBudget = fst (divMod20 totalWeights)
      actionRetained = ensureNonEmpty (dropFour (natTokens exactBudget))
      retained = suc (suc (suc (suc (lengthNat actionRetained))))
  in finishSparseInit h seed actions totalWeights retained
       (sparseNetworkMaskBuild seed actions actionRetained)



{-# COMPILE AGDA2HS uniformInitValue #-}
{-# COMPILE AGDA2HS ensureActionWeights #-}
{-# COMPILE AGDA2HS actionMeanValues #-}
{-# COMPILE AGDA2HS networkMeanValues #-}
{-# COMPILE AGDA2HS actionSigmaValues #-}
{-# COMPILE AGDA2HS networkSigmaValues #-}
{-# COMPILE AGDA2HS initModel #-}

sumTraceDot : List ParamState -> List Double -> Double
sumTraceDot [] _ = 0.0
sumTraceDot (_ ∷ _) [] = 0.0
sumTraceDot (p ∷ ps) (g ∷ gs) =
  withParam p (λ _ trace _ -> trace * g + sumTraceDot ps gs)

dutchTraceParams :
  Double -> Double -> List ParamState -> List Double -> List ParamState
dutchTraceParams _ _ [] _ = []
dutchTraceParams _ _ (_ ∷ _) [] = []
dutchTraceParams gammaLambda correction (p ∷ ps) (g ∷ gs) =
  withParam p (λ w trace envelope ->
    MkParam w
      (gammaLambda * trace + correction * g)
      envelope ∷ dutchTraceParams gammaLambda correction ps gs)

-- StoSignSGD performs descent (weight - lr*sign(gradient)). Negate
-- the True-Online SARSA ascent increment to supply an actual loss gradient.
trueOnlineLossGradient :
  Double -> Double -> List ParamState -> List Double -> List Double
trueOnlineLossGradient _ _ [] _ = []
trueOnlineLossGradient _ _ (_ ∷ _) [] = []
trueOnlineLossGradient scale qDiff (p ∷ ps) (g ∷ gs) =
  withParam p (λ _ trace _ ->
    (qDiff * g - scale * trace) ∷
      trueOnlineLossGradient scale qDiff ps gs)

stoSignUpdateList :
  Double -> Double -> Double -> List ParamState ->
  List Double -> List Double -> List ParamState
stoSignUpdateList _ _ _ [] _ _ = []
stoSignUpdateList _ _ _ (_ ∷ _) [] _ = []
stoSignUpdateList _ _ _ (_ ∷ _) (_ ∷ _) [] = []
stoSignUpdateList beta2 l2Decay learningRate
  (p ∷ ps) (gradient ∷ gradients) (noise ∷ noises) =
  withParam p (λ weight trace oldEnvelope ->
    let envelope = maxDouble (beta2 * oldEnvelope) (absAff gradient)
        direction = gradient + envelope * noise
        step = learningRate * signAff direction
        decay = learningRate * (l2Decay * weight)
        nextWeight = weight - step - decay
    in MkParam nextWeight trace envelope ∷
       stoSignUpdateList beta2 l2Decay learningRate ps gradients noises)

clearDutchTraces : List ParamState -> List ParamState
clearDutchTraces [] = []
clearDutchTraces (p ∷ ps) =
  withParam p (λ weight _ envelope ->
    MkParam weight 0.0 envelope ∷ clearDutchTraces ps)

updateTrueOnlineTransition :
  Hyper -> Int -> Int -> Nat -> Nat -> Nat -> Bool ->
  Double -> Double -> Double -> Double -> Double -> Double ->
  List Double -> List ParamState -> List ParamState
updateTrueOnlineTransition h key0 key1 episode stepIndex site anti
  reward currentQ previousActionGap qOld nextQ nextActionGap currentGradient params =
  withHyper h (λ gamma lambda tau alpha learningRate beta2 l2Decay _ ->
    let previousMunch = alpha * previousActionGap
        nextMunch = alpha * nextActionGap
        kellyReward = kellyLogGrowth reward
        delta = kellyReward + previousMunch
                  + gamma * (nextQ - nextMunch) - currentQ
        qDifference = currentQ - qOld
        gammaLambda = gamma * lambda
        traceDot = sumTraceDot params currentGradient
        correction = 1.0 - (learningRate * gammaLambda) * traceDot
        traceNext = dutchTraceParams gammaLambda correction params currentGradient
        lossGradient = trueOnlineLossGradient
          (delta + qDifference) qDifference traceNext currentGradient
        optimizerNoise = optimizerNoiseList key0 key1 episode stepIndex
          (site + 17) anti (lengthNat params)
    in stoSignUpdateList beta2 l2Decay learningRate
         traceNext lossGradient optimizerNoise)

{-# COMPILE AGDA2HS sumTraceDot #-}
{-# COMPILE AGDA2HS dutchTraceParams #-}
{-# COMPILE AGDA2HS trueOnlineLossGradient #-}
{-# COMPILE AGDA2HS stoSignUpdateList #-}
{-# COMPILE AGDA2HS clearDutchTraces #-}
{-# COMPILE AGDA2HS updateTrueOnlineTransition #-}

natDropNine : Nat -> Nat
natDropNine n = lengthNat (dropNine (natTokens n))

{-# COMPILE AGDA2HS natDropNine #-}

natHalfPairs : Nat -> Nat
natHalfPairs n = fst (foldl countPairs (zero , False) (natTokens n))
  where
    countPairs : Nat × Bool -> Nat -> Nat × Bool
    countPairs (pairs , odd) _ =
      if odd then (pairs + 1 , False) else (pairs , True)

{-# COMPILE AGDA2HS natHalfPairs #-}


minGruQActionCount : List ParamState -> Nat
minGruQActionCount params =
  let actionScalars = natDropNine (paramPairCount params)
      count = natHalfPairs actionScalars
  in if natLeBool 1 count then count else 1

{-# COMPILE AGDA2HS minGruQActionCount #-}



stepModelRaw :
  Hyper -> Model ->
  Int -> Int -> Nat -> Nat -> Nat ->
  Double -> Double -> Double ->
  Bool -> Bool -> Model
stepModelRaw h model key0 key1 episode stepIndex noiseSite
  x0 x1 reward terminal anti =
  withModel model (λ params history previousActionGap qOld hasPending previousAction ->
    withHyper h (λ _ _ tau _ _ _ _ _ ->
      if terminal then
        (let currentQ =
               if hasPending
                 then minGruSequenceQValue params history previousAction
                 else 0.0
             currentGradient =
               if hasPending
                 then minGruSequenceCotangents params history previousAction
                 else listZerosDouble (lengthNat params)
             paramsUpdated =
               if hasPending
                 then updateTrueOnlineTransition h key0 key1 episode stepIndex
                        noiseSite anti reward currentQ previousActionGap qOld 0.0 0.0
                        currentGradient params
                 else params
         in MkModel (clearDutchTraces paramsUpdated) [] 0.0 0.0 False 0)
      else
        (let actionCount = minGruQActionCount params
             noiseVector =
               modelNoiseVector key0 key1 episode zero noiseSite
                 actionCount anti
             frame = MkMinGruFrame x0 x1 noiseVector
             historyNow = appendList history (frame ∷ [])
             scores =
               minGruSequenceQValues params historyNow 0 (natTokens actionCount)
             scaledScores = scaleSparseScores tau scores
             probabilities = sparsemaxProbsAff scaledScores
             uniform =
               uniformForPolicy key0 key1 episode stepIndex noiseSite anti
             sampled = sampleSparsemaxAff uniform scores probabilities
         in withSparseAction sampled (λ action score probability ->
              let actionValueMean =
                    sparseExpectedActionValue scores probabilities
                  actionGap = score - actionValueMean
                  previousCurrentQ =
                    if hasPending
                      then minGruSequenceQValue params history previousAction
                      else 0.0
                  previousGradient =
                    if hasPending
                      then minGruSequenceCotangents params history previousAction
                      else listZerosDouble (lengthNat params)
                  paramsNext =
                    if hasPending
                      then updateTrueOnlineTransition h key0 key1 episode stepIndex
                             noiseSite anti reward previousCurrentQ previousActionGap qOld
                             score actionGap previousGradient params
                      else params
              in MkModel paramsNext historyNow actionGap
                   (if hasPending then score else 0.0) True action))))

{-# COMPILE AGDA2HS stepModelRaw #-}

stepModelConnected :
  (@0 semantics : CanonicalLearnerSemantics) ->
  Hyper ->
  Int -> Int -> Nat -> Nat -> Nat ->
  Double -> Double -> Double ->
  Bool -> Bool -> Model -> Model
stepModelConnected _ h key0 key1 episode stepIndex noiseSite
  x0 x1 reward terminal anti model =
  stepModelRaw h model key0 key1 episode stepIndex noiseSite
    x0 x1 reward terminal anti

stepModelConnectedCRN :
  (@0 semantics : CanonicalLearnerSemantics) ->
  Hyper ->
  Int -> Int -> Nat -> Nat -> Nat ->
  Double -> Double -> Double ->
  Bool -> Bool -> Model -> Model
stepModelConnectedCRN = stepModelConnected

{-# COMPILE AGDA2HS stepModelConnected #-}
{-# COMPILE AGDA2HS stepModelConnectedCRN #-}


record BendManifest : Set where
  no-eta-equality
  constructor mkBendManifest
  field
    runtimeRoots : List Name
    runtimeWhitelist : List Name
    contractionWhitelist : List Name
    chadRoots : List Name
    chadWhitelist : List Name
    trustedAxioms : List Name
    trustedPrimitives : List Name
    trustedTypes : List Name
    runtimeDataTypes : List Name
    dataConstructors : List Name
    trustedInstances : List Name
    trustedUniverses : List Name
    erasedConstraints : List Name
    rewriteRules : List Name
    metatheorySymbols : List Name
    copyPolicy : List (Name × Name)
    copyEliminators : List Name

open BendManifest public

record BendFunctionCertificate : Set where
  no-eta-equality
  constructor mkBendFunctionCertificate
  field
    @0 certifiedFunction : Name
    @0 certifiedAffineUse :
      Exists (List Occur) (\ us -> ctxFromOccs us ⊢ :- (○ tensorOfOccs us))

record BendCertificate : Set where
  no-eta-equality
  constructor mkBendCertificate
  field
    @0 certifiedRoots : List BendFunctionCertificate
    @0 certifiedRuntimeClosure : List Name
    @0 certifiedChadClosure : List Name
    @0 certifiedRewriteRules : List Name
    @0 certifiedMetatheorySymbols : List Name


learnerBendManifest : BendManifest
learnerBendManifest = record
  { runtimeRoots =
      quote initModel
      ∷ quote stepModelConnectedCRN
      ∷ quote modelAction
      ∷ []
  ; runtimeWhitelist =
      quote initModel
      ∷ quote stepModelConnected
      ∷ quote stepModelConnectedCRN
      ∷ quote stepModelRaw
      ∷ quote modelAction
      ∷ quote withModel
      ∷ quote withHyper
      ∷ quote withParam
      ∷ quote withMinGruFrame
      ∷ quote split2
      ∷ quote dupInt
      ∷ quote dupInteger
      ∷ quote dupNat
      ∷ quote dupBool
      ∷ quote philoxWord32UnitDouble
      ∷ quote primNatToFloat
      ∷ quote primFloatTimes
      ∷ quote primFloatMinus
      ∷ quote philoxWord32CenteredDouble
      ∷ quote philoxFirstNat
      ∷ quote philoxSecondNat
      ∷ quote philoxFirstUnit
      ∷ quote philoxFirstCentered
      ∷ quote philoxFirstTwoCentered
      ∷ quote hsDivDouble
      ∷ quote hsExpDouble
      ∷ quote hsLogDouble
      ∷ quote hsSqrtDouble
      ∷ quote absAff
      ∷ quote signAff
      ∷ quote minDouble
      ∷ quote maxDouble
      ∷ quote listZerosDouble
      ∷ quote listSumDouble
      ∷ quote listAtDouble
      ∷ quote kellyFraction
      ∷ quote kellyGrossWealth
      ∷ quote kellyReturnAdmissible
      ∷ quote kellyLogGrowth
      ∷ quote kellyLogGrowthLoss
      ∷ quote normalPolarAttempt
      ∷ quote normalMarsagliaPolarPair
      ∷ quote normalMarsagliaPolar
      ∷ quote signedSqrtNormal
      ∷ quote factorizedNoisePair
      ∷ quote factorizedBiasNoise
      ∷ quote actionNoiseList
      ∷ quote modelNoiseVector
      ∷ quote optimizerNoiseList
      ∷ quote sortDescDouble
      ∷ quote CotMul
      ∷ quote TapeMul
      ∷ quote Haskell.Prelude.lengthNat
      ∷ quote philox4x32Ten
      ∷ quote philoxWordsToInt
      ∷ quote philoxWord32ToInt
      ∷ quote Haskell.Prelude.integerToInt
      ∷ quote Haskell.Prelude.Integer.pos
      ∷ quote intToWord32
      ∷ quote unsafeIntToNat
      ∷ quote philox4x32Core
      ∷ quote philoxRounds32
      ∷ quote philoxRound32
      ∷ quote philoxRoundStep32
      ∷ quote philoxMulHiLo32
      ∷ quote xorWord32
      ∷ quote xorWord32Step32
      ∷ quote xorBit32
      ∷ quote word32
      ∷ quote word32Odd
      ∷ quote word32Half
      ∷ quote appendList
      ∷ quote sigmoidAff
      ∷ quote sigmoidSlopeAff
      ∷ quote pufferCandidateAff
      ∷ quote cotTape
      ∷ quote sigmoidJet
      ∷ quote pufferCandidateJet
      ∷ quote mulCotangentPair
      ∷ quote cotZeros
      ∷ quote listZerosDouble
      ∷ quote cotangentAccumulate
      ∷ quote cotangentWorklist
      ∷ quote iterativeCotangents
      ∷ quote cotIndexAtParam
      ∷ quote cotIndexOfNat
      ∷ quote cotParamValue
      ∷ quote paramWeights
      ∷ quote cotNoisyWeight
      ∷ quote cotFrameNoise
      ∷ quote cotEncoderExpr
      ∷ quote cotMinGruStateStepExpr
      ∷ quote minGruSequenceStateFrom
      ∷ quote minGruSequenceStateExpr
      ∷ quote splitLastMinGruFrame
      ∷ quote minGruSequenceOutputExpr
      ∷ quote minGruSequenceQExpr
      ∷ quote evalCotExpr
      ∷ quote minGruSequenceQValue
      ∷ quote minGruSequenceQValues
      ∷ quote minGruSequenceCotangents
      ∷ quote sortInsertDesc
      ∷ quote sparseThresholdDesc
      ∷ quote sparseRawProbs
      ∷ quote normalizeSparseProbs
      ∷ quote scaleSparseProbs
      ∷ quote addSparseResidual
      ∷ quote sparsemaxProbsAff
      ∷ quote sampleSparseGo
      ∷ quote sampleSparsemaxAff
      ∷ quote withSparseAction
      ∷ quote paramPairCount
      ∷ quote natDropNine
      ∷ quote dropNine
      ∷ quote dropFour
      ∷ quote ensureNonEmpty
      ∷ quote natHalfPairs
      ∷ quote scaleSparseScores
      ∷ quote sparseExpectedActionValue
      ∷ quote initialParamStates
      ∷ quote natLeBool
      ∷ quote natTokens
      ∷ quote divMod20
      ∷ quote SparseMask
      ∷ quote SparseMaskResult
      ∷ quote sparseMaskBits
      ∷ quote sparseMaskSlots
      ∷ quote sparseMaskRetained
      ∷ quote sparseMaskDropResult
      ∷ quote sparseMaskKeepResult
      ∷ quote sparseMaskKeepNext
      ∷ quote sparseMaskBuild
      ∷ quote SparseNetworkMask
      ∷ quote SparseNetworkMaskResult
      ∷ quote sparseNetworkMaskCombine
      ∷ quote sparseNetworkMaskBuild
      ∷ quote sparseNetworkActionSlots
      ∷ quote sparseNetworkSlots
      ∷ quote sparseNetworkRetainedCount
      ∷ quote appendMaskBits
      ∷ quote sparseNetworkWeightBits
      ∷ quote sparseActionParameterMask
      ∷ quote sparseNetworkParameterBits
      ∷ quote sparseActionSigmaParameterMask
      ∷ quote sparseNetworkSigmaParameterBits
      ∷ quote applySparseMask
      ∷ quote ensureActionWeights
      ∷ quote uniformInitValue
      ∷ quote actionMeanValues
      ∷ quote networkMeanValues
      ∷ quote actionSigmaValues
      ∷ quote networkSigmaValues
      ∷ quote SparseInitResult
      ∷ quote finishSparseInit
      ∷ quote sumTraceDot
      ∷ quote dutchTraceParams
      ∷ quote trueOnlineLossGradient
      ∷ quote stoSignUpdateList
      ∷ quote clearDutchTraces
      ∷ quote updateTrueOnlineTransition
      ∷ quote minGruQActionCount
      ∷ quote uniformForPolicy
      ∷ quote Hyper
      ∷ quote ParamState
      ∷ quote Model
      ∷ quote MinGruFrame
      ∷ quote SparseAction
      ∷ quote CotIndex
      ∷ quote CotExpr
      ∷ quote CotTape
      ∷ quote CotFuel
      ∷ quote CotTapeResult
      ∷ quote Int
      ∷ quote Bool
      ∷ quote Integer
      ∷ quote Nat
      ∷ quote Double
      ∷ quote List
      ∷ quote _×_
      ∷ quote AffPair
      ∷ quote Agda.Primitive.Level
      ∷ quote IsTrue
      ∷ quote IsFalse
      ∷ quote ⊤
      ∷ quote True
      ∷ quote False
      ∷ quote zero
      ∷ quote suc
      ∷ quote tt
      ∷ quote []
      ∷ quote MkHyper
      ∷ quote MkParam
      ∷ quote MkModel
      ∷ quote MkMinGruFrame
      ∷ quote MkSparseAction
      ∷ quote sparseMaskNil
      ∷ quote sparseMaskDrop
      ∷ quote sparseMaskKeep
      ∷ quote sparseMaskReady
      ∷ quote sparseMaskUnavailable
      ∷ quote mkSparseNetworkMask
      ∷ quote sparseNetworkMaskReady
      ∷ quote sparseNetworkMaskUnavailable
      ∷ quote sparseInitReady
      ∷ quote sparseInitMaskUnavailable
      ∷ quote CotIndexZero
      ∷ quote CotIndexSuc
      ∷ quote CotConst
      ∷ quote CotVar
      ∷ quote CotAdd
      ∷ quote CotNeg
      ∷ quote CotMul
      ∷ quote CotSigmoid
      ∷ quote CotPufferCandidate
      ∷ quote TapeConst
      ∷ quote TapeVar
      ∷ quote TapeAdd
      ∷ quote TapeNeg
      ∷ quote TapeMul
      ∷ quote TapeSigmoid
      ∷ quote TapePufferCandidate
      ∷ quote CotFuelZero
      ∷ quote CotFuelSuc
      ∷ quote MkCotTapeResult
      ∷ quote withCotTapeResult
      ∷ quote withPair
      ∷ quote Haskell.Prelude.Num._+_
      ∷ quote Haskell.Prelude.Num._-_
      ∷ quote Haskell.Prelude.Num._*_
      ∷ quote Haskell.Prelude.Eq._==_
      ∷ quote Haskell.Prelude.Ord._<_
      ∷ quote Haskell.Prelude.Ord._>_
      ∷ quote Haskell.Prelude.Ord._<=_
      ∷ quote Haskell.Prelude.iNumInt
      ∷ quote Haskell.Prelude.iNumberInt
      ∷ quote Haskell.Prelude.iEqInt
      ∷ quote Haskell.Prelude.iOrdInt
      ∷ quote Agda.Primitive.lzero
      ∷ quote Agda.Primitive.lsuc
      ∷ quote Agda.Primitive._⊔_
      ∷ []

  ; contractionWhitelist =
      quote Int
      ∷ quote Bool
      ∷ quote Integer
      ∷ quote Nat
      ∷ []
  ; chadRoots =
      quote minGruSequenceCotangents
      ∷ quote minGruSequenceQExpr
      ∷ []
  ; chadWhitelist =
      quote minGruSequenceCotangents
      ∷ quote minGruSequenceQExpr
      ∷ quote minGruSequenceStateExpr
      ∷ quote minGruSequenceStateFrom
      ∷ quote minGruSequenceOutputExpr
      ∷ quote cotMinGruStateStepExpr
      ∷ quote cotEncoderExpr
      ∷ quote cotNoisyWeight
      ∷ quote cotFrameNoise
      ∷ quote cotIndexAtParam
      ∷ quote cotIndexOfNat
      ∷ quote cotParamValue
      ∷ quote paramWeights
      ∷ quote cotTape
      ∷ quote sigmoidJet
      ∷ quote pufferCandidateJet
      ∷ quote mulCotangentPair
      ∷ quote cotFuelAdd
      ∷ quote withCotTapeResult
      ∷ quote cotZeros
      ∷ quote listZerosDouble
      ∷ quote cotangentAccumulate
      ∷ quote cotangentWorklist
      ∷ quote iterativeCotangents
      ∷ quote CotIndex
      ∷ quote CotExpr
      ∷ quote CotTape
      ∷ quote CotFuel
      ∷ quote CotTapeResult
      ∷ quote CotConst
      ∷ quote CotVar
      ∷ quote CotAdd
      ∷ quote CotNeg
      ∷ quote CotSigmoid
      ∷ quote CotPufferCandidate
      ∷ quote TapeConst
      ∷ quote TapeVar
      ∷ quote TapeAdd
      ∷ quote TapeNeg
      ∷ quote TapeSigmoid
      ∷ quote TapePufferCandidate
      ∷ quote CotFuelZero
      ∷ quote CotFuelSuc
      ∷ quote MkCotTapeResult
      ∷ quote sigmoidAff
      ∷ quote pufferCandidateAff
      ∷ quote Haskell.Prelude.lengthNat
      ∷ quote split2
      ∷ quote withPair
      ∷ quote withParam
      ∷ quote appendList
      ∷ quote listAtDouble
      ∷ quote withMinGruFrame
      ∷ quote dupNat
      ∷ quote CotMul
      ∷ quote TapeMul
      ∷ quote Haskell.Prelude.Num._+_
      ∷ quote Haskell.Prelude.Ord._<_
      ∷ quote Int
      ∷ quote Bool
      ∷ quote Integer
      ∷ quote Nat
      ∷ quote Double
      ∷ quote List
      ∷ quote _×_
      ∷ quote zero
      ∷ quote suc
      ∷ quote hsDivDouble
      ∷ quote hsExpDouble
      ∷ quote hsLogDouble
      ∷ quote hsSqrtDouble
      ∷ quote sigmoidSlopeAff
      ∷ quote absAff
      ∷ quote Haskell.Prelude.iNumNat
      ∷ quote Haskell.Prelude.iNumberNat
      ∷ quote Haskell.Prelude.iEqNat
      ∷ quote Haskell.Prelude.iOrdNat
      ∷ quote Haskell.Prelude.iNumDouble
      ∷ quote Haskell.Prelude.iNumberDouble
      ∷ quote Haskell.Prelude.iFractionalDouble
      ∷ quote Haskell.Prelude.iFloatingDouble
      ∷ quote Haskell.Prelude.iEqDouble
      ∷ quote Haskell.Prelude.iOrdDouble
      ∷ quote Haskell.Prelude.iNumInt
      ∷ quote dupInt
      ∷ []


  ; trustedAxioms =
      quote Haskell.Prelude.iFractionalDouble
      ∷ quote Haskell.Prelude.iFloatingDouble
      ∷ quote Haskell.Prelude.integerToInt
      ∷ quote unsafeIntToNat
      ∷ []
  ; trustedPrimitives =
      quote Haskell.Prelude.Num._+_
      ∷ quote Haskell.Prelude.Num._-_
      ∷ quote Haskell.Prelude.Num._*_
      ∷ quote Haskell.Prelude.Eq._==_
      ∷ quote Haskell.Prelude.Ord._<_
      ∷ quote Haskell.Prelude.Ord._>_
      ∷ quote Haskell.Prelude.Ord._<=_
      ∷ quote _÷_
      ∷ quote exp
      ∷ quote log
      ∷ quote sqrt
      ∷ quote primNatToFloat
      ∷ quote primFloatTimes
      ∷ quote primFloatMinus
      ∷ []

  ; trustedTypes =
      quote List
      ∷ quote _×_
      ∷ quote Double
      ∷ quote Agda.Primitive.Level
      ∷ []

  ; runtimeDataTypes =
      quote List
      ∷ quote _×_
      ∷ quote Double
      ∷ quote Agda.Primitive.Level
      ∷ quote IsTrue
      ∷ quote IsFalse
      ∷ quote ⊤
      ∷ quote AffPair
      ∷ quote Hyper
      ∷ quote ParamState
      ∷ quote Model
      ∷ quote MinGruFrame
      ∷ quote SparseAction
      ∷ quote SparseMask
      ∷ quote SparseMaskResult
      ∷ quote SparseNetworkMask
      ∷ quote SparseNetworkMaskResult
      ∷ quote SparseInitResult
      ∷ quote CotIndex
      ∷ quote CotExpr
      ∷ quote CotTape
      ∷ quote CotFuel
      ∷ quote CotTapeResult
      ∷ []

  ; dataConstructors =
      quote True
      ∷ quote Haskell.Prelude.Integer.pos
      ∷ quote False
      ∷ quote zero
      ∷ quote suc
      ∷ quote IsTrue.itsTrue
      ∷ quote IsFalse.itsFalse
      ∷ quote tt
      ∷ quote []
      ∷ quote _∷_
      ∷ quote MkAffPair
      ∷ quote MkHyper
      ∷ quote MkParam
      ∷ quote MkModel
      ∷ quote MkMinGruFrame
      ∷ quote MkSparseAction
      ∷ quote sparseMaskNil
      ∷ quote sparseMaskDrop
      ∷ quote sparseMaskKeep
      ∷ quote sparseMaskReady
      ∷ quote sparseMaskUnavailable
      ∷ quote mkSparseNetworkMask
      ∷ quote sparseNetworkMaskReady
      ∷ quote sparseNetworkMaskUnavailable
      ∷ quote sparseInitReady
      ∷ quote sparseInitMaskUnavailable
      ∷ quote CotIndexZero
      ∷ quote CotIndexSuc
      ∷ quote CotConst
      ∷ quote CotVar
      ∷ quote CotAdd
      ∷ quote CotNeg
      ∷ quote CotSigmoid
      ∷ quote CotPufferCandidate
      ∷ quote TapeConst
      ∷ quote TapeVar
      ∷ quote TapeAdd
      ∷ quote TapeNeg
      ∷ quote TapeSigmoid
      ∷ quote TapePufferCandidate
      ∷ quote CotFuelZero
      ∷ quote CotFuelSuc
      ∷ quote MkCotTapeResult
      ∷ []

  ; trustedInstances =
      quote Haskell.Prelude.iNumNat
      ∷ quote Haskell.Prelude.iNumberNat
      ∷ quote Haskell.Prelude.iEqNat
      ∷ quote Haskell.Prelude.iOrdNat
      ∷ quote Haskell.Prelude.iNumInt
      ∷ quote Haskell.Prelude.iNumberInt
      ∷ quote Haskell.Prelude.iEqInt
      ∷ quote Haskell.Prelude.iOrdInt
      ∷ quote Haskell.Prelude.iNumDouble
      ∷ quote Haskell.Prelude.iNumberDouble
      ∷ quote Haskell.Prelude.iEqDouble
      ∷ quote Haskell.Prelude.iOrdDouble
      ∷ []

  ; trustedUniverses =
      quote Agda.Primitive.lzero
      ∷ quote Agda.Primitive.lsuc
      ∷ quote Agda.Primitive._⊔_
      ∷ []
  ; erasedConstraints =
      quote IsTrue
      ∷ []
  ; rewriteRules =
      quote qStepZero
      ∷ quote qStepSmnRule
      ∷ []
  ; metatheorySymbols =
      quote qStep
      ∷ quote qSmn
      ∷ quote qPair
      ∷ quote RunsTo
      ∷ quote qStepSmn
      ∷ quote canonicalLearnerSemantics
      ∷ quote acChoice
      ∷ quote acChoiceN
      ∷ quote ddcNat
      ∷ quote dcNat
      ∷ quote inductiveInvariantDC
      ∷ quote Squash
      ∷ quote squash
      ∷ quote KleeneTrace
      ∷ quote CT
      ∷ quote MLTTSort
      ∷ quote mlSet
      ∷ quote MLTTTerm
      ∷ quote mlRel
      ∷ quote mlSort
      ∷ quote mlProd
      ∷ quote mlLambda
      ∷ quote mlApp
      ∷ quote mlNatTy
      ∷ quote mlZero
      ∷ quote mlSucc
      ∷ quote mlNatElim
      ∷ quote mlEmptyTy
      ∷ quote mlEmptyElim
      ∷ quote mlSigma
      ∷ quote mlPair
      ∷ quote mlFst
      ∷ quote mlSnd
      ∷ quote mlId
      ∷ quote mlRefl
      ∷ quote mlIdElim
      ∷ quote mlQuote
      ∷ quote mlStep
      ∷ quote mlReflect
      ∷ quote mlUpRen
      ∷ quote mlRename
      ∷ quote mlShift
      ∷ quote mlClosedn
      ∷ quote mlIsNf
      ∷ quote mlPairCode
      ∷ quote mlCode1
      ∷ quote mlCode2
      ∷ quote mlCode3
      ∷ quote mlCode4
      ∷ quote mlCode6
      ∷ quote mlEncode
      ∷ quote mlNumeral
      ∷ quote MLTTNatView
      ∷ quote mlNotNumeral
      ∷ quote mlNumeralValue
      ∷ quote mlViewNat
      ∷ quote mlErase
      ∷ quote mlQuoteKernel
      ∷ quote mlQuoteClosedDnfRule
      ∷ quote mlQuoteOpenStuck
      ∷ quote mlQuoteRedexStuck
      ∷ quote mlQuoteErasesLambdaAnnotation
      ∷ quote mlQuoteErasesPairAnnotations
      ∷ quote MLTTKleeneRun
      ∷ quote mkMLTTKleeneRun
      ∷ quote MLTTKleeneRun.mlRunFuel
      ∷ quote MLTTKleeneRun.mlRunOutput
      ∷ quote MLTTKleeneRun.mlRunEvidence
      ∷ quote MLTTOption
      ∷ quote mlNone
      ∷ quote mlSome
      ∷ quote mlFindKleeneRun
      ∷ quote mlNoRunBeforeFirstStep
      ∷ quote mlPartialNatType
      ∷ quote mlTAnd
      ∷ quote mlIsValue
      ∷ quote mlIsNil
      ∷ quote mlShiftPartial
      ∷ quote mlKleeneEvalType
      ∷ quote mlQEvalType
      ∷ quote mlQEvalTerm
      ∷ quote mlStepReady
      ∷ quote mlStepKernel
      ∷ quote mlStepKernelSearch
      ∷ quote mlReflectKernel
      ∷ quote mlReflectKernelSearch
      ∷ quote MLTTProgramRealizes
      ∷ quote MLTTProgramRealizes.mlProgramClosed
      ∷ quote MLTTProgramRealizes.mlProgramDnf
      ∷ quote MLTTProgramRealizes.mlProgramRuns
      ∷ quote mlttProgramCT
      ∷ []
  ; copyPolicy =
      (quote split2 , quote dupInt)
      ∷ (quote split2 , quote dupInteger)
      ∷ (quote split2 , quote dupNat)
      ∷ (quote split2 , quote dupBool)
      ∷ []
  ; copyEliminators =
      quote split2
      ∷ []

  }
-- ============================================================================
-- SECTION I (CONTINUED). METAPROGRAMMING CLOSURE
-- Reflection's quoted runtime registry follows declarations it certifies; this
-- is the closing block of the single metatheory + metaprogramming section.
-- ============================================================================

module ReflectionAudit where

  private
    instance
      iIsStringRefl : IsString ReflString
      iIsStringRefl .IsString.Constraint _ = ⊤
      iIsStringRefl .IsString.fromString s = s

  infixl 1 _>>=TC_ _>>TC_

  _>>=TC_ : ∀ {a b : Set} -> TC a -> (a -> TC b) -> TC b
  _>>=TC_ = bindTC

  _>>TC_ : ∀ {a b : Set} -> TC a -> TC b -> TC b
  m >>TC n = m >>=TC (\ _ -> n)

  appendNames : List Name -> List Name -> List Name
  appendNames [] ys = ys
  appendNames (x ∷ xs) ys = x ∷ appendNames xs ys

  nameMember : Name -> List Name -> Bool
  nameMember _ [] = False
  nameMember x (y ∷ ys) = primQNameEquality x y || nameMember x ys

  removeName : Name -> List Name -> List Name
  removeName _ [] = []
  removeName x (y ∷ ys) =
    if primQNameEquality x y then removeName x ys else y ∷ removeName x ys

  appendNats : List Nat -> List Nat -> List Nat
  appendNats [] ys = ys
  appendNats (x ∷ xs) ys = x ∷ appendNats xs ys

  copyBoundaryMember : Name -> List (Name × Name) -> Bool
  copyBoundaryMember _ [] = False
  copyBoundaryMember owner ((boundary , _) ∷ policies) =
    primQNameEquality owner boundary || copyBoundaryMember owner policies

  rawCopyMember : Name -> List (Name × Name) -> Bool
  rawCopyMember _ [] = False
  rawCopyMember raw ((_ , candidate) ∷ policies) =
    primQNameEquality raw candidate || rawCopyMember raw policies


  isQuantityRuntime : Quantity -> Bool
  isQuantityRuntime quantity-0 = False
  isQuantityRuntime quantity-ω = True

  isSortOrLevel : Term -> Bool
  isSortOrLevel (agda-sort _) = True
  isSortOrLevel (def nm [])   = primQNameEquality nm (quote Agda.Primitive.Level)
  isSortOrLevel _             = False

  isErasedDomain : Arg ReflType -> Bool
  isErasedDomain (arg (arg-info _ (modality _ q)) ty) =
    not (isQuantityRuntime q) || isSortOrLevel ty

  isRuntimeArg : ArgInfo -> Bool
  isRuntimeArg (arg-info _ (modality _ q)) = isQuantityRuntime q

  isVisibleArg : ArgInfo -> Bool
  isVisibleArg (arg-info visible _)   = True
  isVisibleArg (arg-info hidden _)    = False
  isVisibleArg (arg-info instance′ _) = False

  auditNatEq : Nat -> Nat -> Bool
  auditNatEq zero    zero    = True
  auditNatEq zero    (suc _) = False
  auditNatEq (suc _) zero    = False
  auditNatEq (suc a) (suc b) = auditNatEq a b

  natLe : Nat -> Nat -> Bool
  natLe zero    _       = True
  natLe (suc _) zero    = False
  natLe (suc a) (suc b) = natLe a b

  natAdd : Nat -> Nat -> Nat
  natAdd zero    b = b
  natAdd (suc a) b = suc (natAdd a b)

  natMax : Nat -> Nat -> Nat
  natMax zero    b       = b
  natMax (suc a) zero    = suc a
  natMax (suc a) (suc b) = suc (natMax a b)

  natMem : Nat -> List Nat -> Bool
  natMem _ []       = False
  natMem x (y ∷ ys) = auditNatEq x y || natMem x ys

  shiftIdxs : List Nat -> List Nat
  shiftIdxs []       = []
  shiftIdxs (x ∷ xs) = suc x ∷ shiftIdxs xs

  shiftNIdxs : Nat -> List Nat -> List Nat
  shiftNIdxs zero    xs = xs
  shiftNIdxs (suc n) xs = shiftNIdxs n (shiftIdxs xs)

  listLen : ∀ {A : Set} -> List A -> Nat
  listLen []       = zero
  listLen (_ ∷ xs) = suc (listLen xs)

  incAt : Nat -> List Nat -> List Nat
  incAt zero    []       = suc zero ∷ []
  incAt zero    (c ∷ cs) = suc c ∷ cs
  incAt (suc n) []       = zero ∷ incAt n []
  incAt (suc n) (c ∷ cs) = c ∷ incAt n cs

  vecAdd : List Nat -> List Nat -> List Nat
  vecAdd []       ys       = ys
  vecAdd (x ∷ xs) []       = x ∷ xs
  vecAdd (x ∷ xs) (y ∷ ys) = natAdd x y ∷ vecAdd xs ys

  vecMax : List Nat -> List Nat -> List Nat
  vecMax []       ys       = ys
  vecMax (x ∷ xs) []       = x ∷ xs
  vecMax (x ∷ xs) (y ∷ ys) = natMax x y ∷ vecMax xs ys

  allZeroCounts : List Nat -> Bool
  allZeroCounts []       = True
  allZeroCounts (c ∷ cs) = auditNatEq c zero && allZeroCounts cs

  revAcc : ∀ {A : Set} -> List A -> List A -> List A
  revAcc acc []       = acc
  revAcc acc (x ∷ xs) = revAcc (x ∷ acc) xs

  reverseList : ∀ {A : Set} -> List A -> List A
  reverseList xs = revAcc [] xs

  collectErasedIdxs : Nat -> List (Σ ReflString (\ _ -> Arg ReflType)) -> List Nat
  collectErasedIdxs _ [] = []
  collectErasedIdxs idx ((_ Σ, dom) ∷ ts) =
    if isErasedDomain dom
      then idx ∷ collectErasedIdxs (suc idx) ts
      else collectErasedIdxs (suc idx) ts

  popLam0 : (List Nat × Bool) -> (List Nat × Bool)
  popLam0 ([]      , ok) = ([] , ok)
  popLam0 (c0 ∷ cs , ok) = (cs , ok && natLe c0 (suc zero))

  peelTel : List (Σ ReflString (\ _ -> Arg ReflType)) -> List Nat -> (List Occur × (Bool × List Nat))
  peelTel [] bcs = ([] , (True , bcs))
  peelTel ((_ Σ, dom) ∷ ts) [] with peelTel ts []
  ... | (occs , (ok , remCs)) = (□ ∷ occs , (ok , remCs))
  peelTel ((_ Σ, dom) ∷ ts) (c ∷ cs) with peelTel ts cs
  ... | (occs , (okRest , remCs)) with isErasedDomain dom
  ...   | True  = (□ ∷ occs , (okRest && auditNatEq c zero , remCs))
  ...   | False = ((if auditNatEq c (suc zero) then ■ else □) ∷ occs , (okRest && natLe c (suc zero) , remCs))

  isPrimitiveCopyBoundary : Name -> Bool
  isPrimitiveCopyBoundary fn = copyBoundaryMember fn (copyPolicy learnerBendManifest)

  isRawDup : Name -> Bool
  isRawDup nm = rawCopyMember nm (copyPolicy learnerBendManifest)

  trustedAxiom : Name -> Bool
  trustedAxiom nm = nameMember nm (trustedAxioms learnerBendManifest)

  trustedPrimitive : Name -> Bool
  trustedPrimitive nm = nameMember nm (trustedPrimitives learnerBendManifest)

  isContractionType : Name -> Bool
  isContractionType nm = nameMember nm (contractionWhitelist learnerBendManifest)

  trustedType : Name -> Bool
  trustedType nm =
    nameMember nm (trustedTypes learnerBendManifest) || isContractionType nm

  isAllowedDataCon : Name -> Bool
  isAllowedDataCon nm = nameMember nm (dataConstructors learnerBendManifest)

  trustedInstance : Name -> Bool
  trustedInstance nm = nameMember nm (trustedInstances learnerBendManifest)

  trustedUniverse : Name -> Bool
  trustedUniverse nm = nameMember nm (trustedUniverses learnerBendManifest)

  -- Universe constructors occur in reflected type applications, not as
  -- live runtime values. Their heads are restricted by trustedUniverses.
  isUniverseLevelTerm : Term -> Bool
  isUniverseLevelTerm (def nm _) = trustedUniverse nm
  isUniverseLevelTerm _ = False

  @0 lzeroIsUniverseLevel :
    isUniverseLevelTerm (def (quote Agda.Primitive.lzero) []) ≡ True
  lzeroIsUniverseLevel = refl

  isAgda2HsErasedConstraint : Name -> Bool
  isAgda2HsErasedConstraint nm = nameMember nm (erasedConstraints learnerBendManifest)

  isAllowedRuntimeData : Name -> Bool
  isAllowedRuntimeData nm =
    nameMember nm (runtimeDataTypes learnerBendManifest) || isContractionType nm

  isAllowedRewriteRule : Name -> Bool
  isAllowedRewriteRule nm = nameMember nm (rewriteRules learnerBendManifest)

  isAllowedSmnDdcSymbol : Name -> Bool
  isAllowedSmnDdcSymbol nm = nameMember nm (metatheorySymbols learnerBendManifest)

  isLeafAllowed : List Name -> Name -> Name -> Bool
  isLeafAllowed wl owner fn =
    nameMember fn wl &&
    ( trustedAxiom fn ||
      trustedPrimitive fn ||
      trustedType fn ||
      trustedInstance fn ||
      trustedUniverse fn ||
      isRawDup fn
    )

  mutual
    auditPattern : List Name -> Refl.Pattern -> Bool
    auditPattern wl (Refl.con c ps) =
      nameMember c wl && isAllowedDataCon c && auditPatterns wl ps
    auditPattern _ (Refl.var _)    = True
    auditPattern _ (Refl.lit _)    = True
    auditPattern _ (Refl.dot _)    = False
    auditPattern _ (Refl.proj _)   = False
    auditPattern _ (Refl.absurd _) = False

    auditPatterns : List Name -> List (Arg Refl.Pattern) -> Bool
    auditPatterns _ [] = True
    auditPatterns wl (arg _ p ∷ ps) =
      auditPattern wl p && auditPatterns wl ps

    isTypeLevelArg : List Nat -> Term -> Bool
    isTypeLevelArg erasedIdxs (var k [])    = natMem k erasedIdxs
    isTypeLevelArg _          (agda-sort _) = True
    isTypeLevelArg erasedIdxs (reflPi (arg _ d) (reflAbs _ c)) =
      isTypeLevelArg erasedIdxs d &&
      isTypeLevelArg (if isSortOrLevel d then zero ∷ shiftIdxs erasedIdxs else shiftIdxs erasedIdxs) c
    isTypeLevelArg erasedIdxs (def nm es) =
      (isAllowedRuntimeData nm || trustedUniverse nm) && allTypeLevelArgs erasedIdxs es
    isTypeLevelArg _ _ = False

    allTypeLevelArgs : List Nat -> List (Arg Term) -> Bool
    allTypeLevelArgs _ [] = True
    allTypeLevelArgs erasedIdxs (arg _ t ∷ es) =
      isTypeLevelArg erasedIdxs t && allTypeLevelArgs erasedIdxs es

    auditTermVec : List Name -> List Nat -> Bool -> Term -> (List Nat × Bool)
    auditTermVec wl erasedIdxs _ (var x es) =
      let (ec , ok) = auditElimsVec wl erasedIdxs False es
      in (incAt x ec , ok)
    auditTermVec wl erasedIdxs _ (con c es) =
      let (ec , ok) = auditElimsVec wl erasedIdxs False es
      in (ec , ok && nameMember c wl && isAllowedDataCon c)
    auditTermVec wl erasedIdxs allowDup (def f es) =
      if nameMember f (copyEliminators learnerBendManifest)
        then (let (ec , ok) = auditCopyPairSpine wl erasedIdxs es
              in (ec , ok && nameMember f wl))
        else if isRawDup f then ([] , False)
        else (let (ec , ok) = auditElimsVec wl erasedIdxs False es
              in (ec , ok && nameMember f wl))
    auditTermVec wl erasedIdxs _ (lam _ (reflAbs _ body)) =
      popLam0 (auditTermVec wl (shiftIdxs erasedIdxs) False body)
    auditTermVec _ _ _ (pat-lam [] _) = ([] , False)
    auditTermVec wl erasedIdxs _ (pat-lam (c ∷ cs) es) =
      let (ec , eok) = auditElimsVec wl erasedIdxs False es
          (cc , cok) = auditClausesVec wl erasedIdxs False (c ∷ cs)
      in (vecAdd ec cc , eok && cok)
    auditTermVec _ _ _ (lit _)       = ([] , True)
    auditTermVec _ _ _ (meta _ _)    = ([] , False)
    auditTermVec _ _ _ unknown       = ([] , False)
    auditTermVec _ _ _ (reflPi _ _)  = ([] , False)
    auditTermVec _ _ _ (agda-sort _) = ([] , False)

    auditCopyPairSpine : List Name -> List Nat -> List (Arg Term) -> (List Nat × Bool)
    auditCopyPairSpine _ _ [] = ([] , False)
    auditCopyPairSpine wl erasedIdxs (arg info term ∷ es) with isRuntimeArg info
    ... | False = auditCopyPairSpine wl erasedIdxs es
    ... | True with isVisibleArg info
    ...   | False =
      if isTypeLevelArg erasedIdxs term
        then auditCopyPairSpine wl erasedIdxs es
        else ([] , False)
    ...   | True =
      let (c1 , ok1) = auditCopyArgument wl erasedIdxs term
          (c2 , ok2) = auditElimsVec wl erasedIdxs False es
      in (vecAdd c1 c2 , ok1 && ok2)

    auditCopyArgument : List Name -> List Nat -> Term -> (List Nat × Bool)
    auditCopyArgument wl erasedIdxs (def f es) =
      let (ec , ok) = auditElimsVec wl erasedIdxs False es
      in (ec , ok && nameMember f wl && isRawDup f)
    auditCopyArgument _ _ _ = ([] , False)

    auditElimsVec : List Name -> List Nat -> Bool -> List (Arg Term) -> (List Nat × Bool)
    auditElimsVec _ _ _ [] = ([] , True)
    auditElimsVec wl erasedIdxs allowDup (arg info t ∷ es) with isRuntimeArg info
    ... | False = auditElimsVec wl erasedIdxs allowDup es
    ... | True  =
      if (not (isVisibleArg info)) && isTypeLevelArg erasedIdxs t
        then auditElimsVec wl erasedIdxs allowDup es
        else (let (c1 , ok1) = auditTermVec wl erasedIdxs allowDup t
                  (c2 , ok2) = auditElimsVec wl erasedIdxs allowDup es
              in (vecAdd c1 c2 , ok1 && ok2))

    auditClausesVec : List Name -> List Nat -> Bool -> List Clause -> (List Nat × Bool)
    auditClausesVec _ _ _ [] = ([] , True)
    auditClausesVec _ _ _ (absurd-clause _ _ ∷ _) = ([] , False)
    auditClausesVec wl outerErased allowDup (clause tel ps body ∷ cs) =
      let pok                    = auditPatterns wl ps
          revTel                 = reverseList tel
          innerErased            = appendNats (collectErasedIdxs zero revTel) (shiftNIdxs (listLen tel) outerErased)
          (bcs , bok)            = auditTermVec wl innerErased allowDup body
          (_ , (inOk , outerCs)) = peelTel revTel bcs
          (ccs , cok)            = auditClausesVec wl outerErased allowDup cs
      in (vecMax outerCs ccs , pok && bok && inOk && cok)

  mergeOcc : Occur -> Occur -> Occur
  mergeOcc □ □ = □
  mergeOcc _ _ = ■

  lubOccsFlex : List Occur -> List Occur -> List Occur
  lubOccsFlex []       ys       = ys
  lubOccsFlex xs       []       = xs
  lubOccsFlex (x ∷ xs) (y ∷ ys) = mergeOcc x y ∷ lubOccsFlex xs ys

  auditClauseBody : List Name -> Bool -> List (Σ ReflString (\ _ -> Arg ReflType)) -> List (Arg Refl.Pattern) -> Term -> (List Occur × Bool)
  auditClauseBody wl allowDup tel ps body =
    let pok                    = auditPatterns wl ps
        revTel                 = reverseList tel
        erasedIdxs             = collectErasedIdxs zero revTel
        (bcs , bok)            = auditTermVec wl erasedIdxs allowDup body
        (occs , (inOk , remCs)) = peelTel revTel bcs
    in (reverseList occs , pok && bok && inOk && allZeroCounts remCs)

  auditTopClausesAcc : List Name -> Bool -> List Occur -> List Clause -> (List Occur × Bool)
  auditTopClausesAcc _ _ acc [] = (acc , True)
  auditTopClausesAcc _ _ _ (absurd-clause _ _ ∷ _) = ([] , False)
  auditTopClausesAcc wl allowDup acc (clause tel ps body ∷ cs) =
    let (o1 , ok1)  = auditClauseBody wl allowDup tel ps body
        (res , okR) = auditTopClausesAcc wl allowDup (lubOccsFlex acc o1) cs
    in (res , ok1 && okR)

  auditTopClauses : List Name -> Bool -> List Clause -> (List Occur × Bool)
  auditTopClauses _ _ [] = ([] , False)
  auditTopClauses _ _ (absurd-clause _ _ ∷ _) = ([] , False)
  auditTopClauses wl allowDup (clause tel ps body ∷ cs) =
    let (o1 , ok1)  = auditClauseBody wl allowDup tel ps body
        (res , okR) = auditTopClausesAcc wl allowDup o1 cs
    in (res , ok1 && okR)

  mutual
    refsTerm : Term -> List Name
    refsTerm (var _ es) = refsElims es
    refsTerm (con c es) = c ∷ refsElims es
    refsTerm (def f es) = f ∷ refsElims es
    refsTerm (lam _ (reflAbs _ body)) = refsTerm body
    refsTerm (pat-lam cs es) = appendNames (refsElims es) (refsClauses cs)
    refsTerm (meta _ es) = refsElims es
    refsTerm _ = []

    refsElims : List (Arg Term) -> List Name
    refsElims [] = []
    refsElims (arg info term ∷ es) =
      if isRuntimeArg info then appendNames (refsTerm term) (refsElims es) else refsElims es

    refsPat : Refl.Pattern -> List Name
    refsPat (Refl.con c ps) = c ∷ refsPats ps
    refsPat (Refl.dot t)    = refsTerm t
    refsPat (Refl.proj f)   = f ∷ []
    refsPat _               = []

    refsPats : List (Arg Refl.Pattern) -> List Name
    refsPats [] = []
    refsPats (arg _ p ∷ ps) = appendNames (refsPat p) (refsPats ps)

    refsClauses : List Clause -> List Name
    refsClauses [] = []
    refsClauses (absurd-clause _ ps ∷ cs) = appendNames (refsPats ps) (refsClauses cs)
    refsClauses (clause _ ps body ∷ cs) = appendNames (refsPats ps) (appendNames (refsTerm body) (refsClauses cs))

  @0 intCopyAdapterAccepted :
    auditCopyArgument (quote dupInt ∷ []) [] (def (quote dupInt) []) ≡ ([] , True)
  intCopyAdapterAccepted = refl

  @0 integerCopyAdapterAccepted :
    auditCopyArgument (quote dupInteger ∷ []) [] (def (quote dupInteger) []) ≡ ([] , True)
  integerCopyAdapterAccepted = refl

  @0 natCopyAdapterAccepted :
    auditCopyArgument (quote dupNat ∷ []) [] (def (quote dupNat) []) ≡ ([] , True)
  natCopyAdapterAccepted = refl

  @0 boolCopyAdapterAccepted :
    auditCopyArgument (quote dupBool ∷ []) [] (def (quote dupBool) []) ≡ ([] , True)
  boolCopyAdapterAccepted = refl

  @0 unapprovedCopyAdapterRejected :
    auditCopyArgument (quote dupNat ∷ []) [] (def (quote dupInt) []) ≡ ([] , False)
  unapprovedCopyAdapterRejected = refl

  @0 rawCopyOutsideSplit2Rejected :
    auditTermVec (quote dupInt ∷ []) [] False (def (quote dupInt) []) ≡ ([] , False)
  rawCopyOutsideSplit2Rejected = refl



  isZeroSort : Refl.Sort -> Bool
  isZeroSort (Refl.lit zero) = True
  isZeroSort _               = False

  isSet0Sort : Term -> Bool
  isSet0Sort (agda-sort s) = isZeroSort s
  isSet0Sort _             = False

  mutual
    noOccIn : Name -> Term -> Bool
    noOccIn d (var _ es) = noOccInArgs d es
    noOccIn d (con c es) = not (primQNameEquality d c) && noOccInArgs d es
    noOccIn d (def f es) = not (primQNameEquality d f) && noOccInArgs d es
    noOccIn d (lam _ (reflAbs _ b)) = noOccIn d b
    noOccIn d (reflPi (arg _ a) (reflAbs _ b)) = noOccIn d a && noOccIn d b
    noOccIn _ (lit _) = True
    noOccIn _ (agda-sort _) = True
    noOccIn _ _ = False

    noOccInArgs : Name -> List (Arg Term) -> Bool
    noOccInArgs _ [] = True
    noOccInArgs d (arg info t ∷ es) =
      if isRuntimeArg info then noOccIn d t && noOccInArgs d es else noOccInArgs d es

    posField : Name -> Term -> Bool
    posField d (reflPi (arg info dom) (reflAbs _ cod)) =
      if isErasedDomain (arg info dom)
        then posField d cod
        else noOccIn d dom && posField d cod
    posField _ t = auditValType t

    auditStrictlyPositive : Name -> ReflType -> Bool
    auditStrictlyPositive d (reflPi (arg info dom) (reflAbs _ cod)) =
      if isErasedDomain (arg info dom)
        then auditStrictlyPositive d cod
        else posField d dom && auditStrictlyPositive d cod
    auditStrictlyPositive _ t = auditValType t

    auditValType : Term -> Bool
    auditValType (var _ es) = auditValTypeArgs es
    auditValType (def d es) = isAllowedRuntimeData d && auditValTypeArgs es
    auditValType (con c es) = isAllowedDataCon c && auditValTypeArgs es
    auditValType (lit _)    = True
    auditValType (reflPi (arg info d) (reflAbs _ c)) with isErasedDomain (arg info d)
    ... | True  = auditValType c
    ... | False = auditValType d && auditValType c
    auditValType _ = False

    auditValTypeArgs : List (Arg Term) -> Bool
    auditValTypeArgs [] = True
    auditValTypeArgs (arg info t ∷ es) =
      if isRuntimeArg info && not (isUniverseLevelTerm t)
        then auditValType t && auditValTypeArgs es
        else auditValTypeArgs es

    refsValType : Term -> List Name
    refsValType (var _ es) = refsTypeArgs es
    refsValType (def d es) = d ∷ refsTypeArgs es
    refsValType (con c es) = c ∷ refsTypeArgs es
    refsValType (reflPi (arg info d) (reflAbs _ c)) with isErasedDomain (arg info d)
    ... | True  = refsValType c
    ... | False = appendNames (refsValType d) (refsValType c)
    refsValType _ = []

    refsTypeArgs : List (Arg Term) -> List Name
    refsTypeArgs [] = []
    refsTypeArgs (arg info t ∷ es) =
      if isRuntimeArg info then appendNames (refsValType t) (refsTypeArgs es) else refsTypeArgs es

    refsPolType : ReflType -> List Name
    refsPolType (reflPi (arg info d) (reflAbs _ c)) with isErasedDomain (arg info d)
    ... | True  = refsPolType c
    ... | False = appendNames (refsValType d) (refsPolType c)
    refsPolType (var _ es) = refsTypeArgs es
    refsPolType (def d es) = d ∷ refsTypeArgs es
    refsPolType (con c es) = c ∷ refsTypeArgs es
    refsPolType _          = []

  isSet0DataSig : ReflType -> Bool
  isSet0DataSig (agda-sort s) = isZeroSort s
  isSet0DataSig (reflPi (arg _ dom) (reflAbs _ cod)) =
    (isSet0Sort dom || auditValType dom) && isSet0DataSig cod
  isSet0DataSig _ = False

  auditPolType : ReflType -> Bool
  auditPolType (reflPi (arg info d) (reflAbs _ c)) with isErasedDomain (arg info d)
  ... | True  = auditPolType c
  ... | False = auditValType d && auditPolType c
  auditPolType (var _ es) = auditValTypeArgs es
  auditPolType (def d es) = isAllowedRuntimeData d && auditValTypeArgs es
  auditPolType (con c es) = isAllowedDataCon c && auditValTypeArgs es
  auditPolType (lit _)    = True
  auditPolType _          = False

  checkNoMutualSelf : Name -> List Name -> List Name -> Bool
  checkNoMutualSelf _ _ [] = True
  checkNoMutualSelf self stackSeen (r ∷ rs) =
    if (not (primQNameEquality r self)) && nameMember r stackSeen
      then False
      else checkNoMutualSelf self stackSeen rs


  -- A completed helper may be shared; only references into the active path
  -- constitute a mutual-recursion back edge.
  auditSingleFn : List Name -> List Name -> Name -> TC (List Occur × List Name)
  auditSingleFn wl stackSeen fn =
    Refl.withReconstructed True (getDefinition fn)
      >>=TC \ d -> caseDef d
    where
      caseDef : Definition -> TC (List Occur × List Name)
      caseDef (function cs) =
        Refl.withReconstructed True (getType fn)
          >>=TC \ ty ->
            let (occs , affineOK) = auditTopClauses wl (isPrimitiveCopyBoundary fn) cs
                refs = appendNames (refsClauses cs) (refsPolType ty)
                polOK = auditPolType ty
                acycOK = checkNoMutualSelf fn stackSeen refs
                chadOK = nameMember fn wl
            in if not chadOK then
                 typeError (strErr "Iterative-CHAD global whitelist violation: " ∷ strErr (primShowQName fn) ∷ [])
               else if not polOK then
                 typeError (strErr "Bend/QTT live-dead wall violation in " ∷ strErr (primShowQName fn) ∷ [])
               else if not acycOK then
                 typeError (strErr "Mutual recursion cycle banned in live runtime: " ∷ strErr (primShowQName fn) ∷ [])
               else if not affineOK then
                 typeError (strErr "Affine-use violation in " ∷ strErr (primShowQName fn) ∷ [])
               else returnTC (occs , refs)
      caseDef (data-type _ cs) =
        if not (nameMember fn wl && isAllowedRuntimeData fn)
          then typeError (strErr "Un-whitelisted datatype in live runtime: " ∷ strErr (primShowQName fn) ∷ [])
          else if isAgda2HsErasedConstraint fn
            then returnTC ([] , cs)
          else
            Refl.withReconstructed True (getType fn)
              >>=TC \ ty ->
                if not (isSet0DataSig ty)
                  then typeError (strErr "Non-Set0 datatype in live runtime: " ∷ strErr (primShowQName fn) ∷ [])
                  else returnTC ([] , cs)
      caseDef (record-type c _) =
        if not (nameMember fn wl && isAllowedRuntimeData fn)
          then typeError (strErr "Un-whitelisted record in live runtime: " ∷ strErr (primShowQName fn) ∷ [])
          else
            Refl.withReconstructed True (getType fn)
              >>=TC \ ty ->
                if not (isSet0DataSig ty)
                  then typeError (strErr "Non-Set0 record in live runtime: " ∷ strErr (primShowQName fn) ∷ [])
                  else returnTC ([] , c ∷ [])
      caseDef (data-cons d _) =
        if not (nameMember d wl && nameMember fn wl &&
                isAllowedRuntimeData d && isAllowedDataCon fn)
          then typeError (strErr "Un-whitelisted constructor: " ∷ strErr (primShowQName fn) ∷ [])
          else
            Refl.withReconstructed True (getType fn)
              >>=TC \ ty ->
                if not (auditStrictlyPositive d ty)
                  then typeError (strErr "Non-positive or dead-wall constructor: " ∷ strErr (primShowQName fn) ∷ [])
                  -- The constructor's result type necessarily names its
                  -- owning datatype. That edge is already covered by the
                  -- parent data-type audit, not a runtime recursion edge.
                  else returnTC ([] , removeName d (refsPolType ty))
      caseDef axiom =
        if nameMember fn wl && (trustedAxiom fn || trustedType fn || trustedInstance fn)
          then returnTC ([] , [])
          else typeError (strErr "Un-whitelisted axiom in affine runtime closure: " ∷ strErr (primShowQName fn) ∷ [])
      caseDef prim-fun =
        if nameMember fn wl && trustedPrimitive fn
          then returnTC ([] , [])
          else typeError (strErr "Un-whitelisted primitive in affine runtime closure: " ∷ strErr (primShowQName fn) ∷ [])

  -- Each live symbol must be in the canonical whitelist before it is treated
  -- as a completed node. Active ancestors remain distinct from completed DAG
  -- nodes, so shared helpers are accepted while true mutual recursion fails.
  mutual
    auditClosure : Nat -> List Name -> List Name -> List Name -> Name -> Name -> TC (List Name)
    auditClosure zero wl seen ancestors owner fn =
      if not (nameMember fn wl)
        then typeError (strErr "Symbol absent from global runtime whitelist: " ∷ strErr (primShowQName fn) ∷ [])
      else if nameMember fn ancestors
        then typeError (strErr "Mutual recursion cycle banned in live runtime: " ∷ strErr (primShowQName fn) ∷ [])
      else if nameMember fn seen then returnTC seen
      else if isLeafAllowed wl owner fn then returnTC (fn ∷ seen)
      else typeError (strErr "Affine closure traversal exceeded fuel bound" ∷ [])
    auditClosure (suc fuel) wl seen ancestors owner fn =
      if not (nameMember fn wl)
        then typeError (strErr "Symbol absent from global runtime whitelist: " ∷ strErr (primShowQName fn) ∷ [])
      else if nameMember fn ancestors
        then typeError (strErr "Mutual recursion cycle banned in live runtime: " ∷ strErr (primShowQName fn) ∷ [])
      else if nameMember fn seen then returnTC seen
      else if isLeafAllowed wl owner fn then returnTC (fn ∷ seen)
      else auditSingleFn wl (fn ∷ ancestors) fn >>=TC \ (_ , refs) ->
        auditRefs fuel wl (fn ∷ seen) fn (fn ∷ ancestors) refs

    auditRefs : Nat -> List Name -> List Name -> Name -> List Name -> List Name -> TC (List Name)
    auditRefs _ _ seen _ _ [] = returnTC seen
    auditRefs zero _ _ _ _ (_ ∷ _) =
      typeError (strErr "Affine closure traversal exceeded fuel bound" ∷ [])
    auditRefs (suc fuel) wl seen owner ancestors (r ∷ rs) =
      if primQNameEquality r owner
        then auditRefs fuel wl seen owner ancestors rs
      else if nameMember r ancestors
        then typeError (strErr "Mutual recursion cycle banned in live runtime: " ∷ strErr (primShowQName r) ∷ [])
      else auditClosure fuel wl seen ancestors owner r >>=TC \ seen′ ->
        auditRefs fuel wl seen′ owner ancestors rs

  collectAndCheck : Nat -> List Name -> List Name -> List Name -> TC (List Name)
  collectAndCheck zero _ _ (_ ∷ _) =
    typeError (strErr "Affine closure traversal exceeded fuel bound" ∷ [])
  collectAndCheck _ _ seen [] = returnTC seen
  collectAndCheck (suc fuel) wl seen (fn ∷ queue) =
    auditClosure fuel wl seen [] fn fn >>=TC \ seen′ ->
      collectAndCheck fuel wl seen′ queue

  checkRewriteList : List Name -> TC ⊤
  checkRewriteList [] = returnTC tt
  checkRewriteList (r ∷ rs) =
    if not (isAllowedRewriteRule r)
      then typeError (strErr "Un-whitelisted rewrite rule: " ∷ strErr (primShowQName r) ∷ [])
      else Refl.withReconstructed True (getType r) >>TC checkRewriteList rs

  checkSmnDdcList : List Name -> TC ⊤
  checkSmnDdcList [] = returnTC tt
  checkSmnDdcList (s ∷ ss) =
    if not (isAllowedSmnDdcSymbol s)
      then typeError (strErr "Un-whitelisted SMN/DDC reflection symbol: " ∷ strErr (primShowQName s) ∷ [])
      else Refl.withReconstructed True (getDefinition s) >>TC
           Refl.withReconstructed True (getType s) >>TC
           checkSmnDdcList ss
  rootCertificatesWith : List Name -> List Name -> TC (List BendFunctionCertificate)
  rootCertificatesWith _ [] = returnTC []
  rootCertificatesWith wl (fn ∷ fns) =
    auditSingleFn wl [] fn >>=TC \ (occs , _) ->
      rootCertificatesWith wl fns >>=TC \ rest ->
        returnTC (mkBendFunctionCertificate fn (mkAffCert occs) ∷ rest)

  rootCertificates : List Name -> TC (List BendFunctionCertificate)
  rootCertificates = rootCertificatesWith (runtimeWhitelist learnerBendManifest)

  macro
    deriveBend : Term -> TC ⊤
    deriveBend hole =
      checkRewriteList (rewriteRules learnerBendManifest) >>TC
      checkSmnDdcList (metatheorySymbols learnerBendManifest) >>TC
      collectAndCheck 4096 (runtimeWhitelist learnerBendManifest) [] (runtimeRoots learnerBendManifest) >>=TC \ closure ->
        collectAndCheck 4096 (chadWhitelist learnerBendManifest) [] (chadRoots learnerBendManifest) >>=TC \ chadClosure ->
        rootCertificates (runtimeRoots learnerBendManifest) >>=TC \ roots ->
        quoteTC roots >>=TC \ qRoots ->
        quoteTC closure >>=TC \ qClosure ->
        quoteTC chadClosure >>=TC \ qChadClosure ->
        quoteTC (rewriteRules learnerBendManifest) >>=TC \ qRewrites ->
        quoteTC (metatheorySymbols learnerBendManifest) >>=TC \ qMetatheory ->
          unify hole
            (con (quote mkBendCertificate)
              (arg (arg-info visible (modality relevant quantity-0)) qRoots ∷
               arg (arg-info visible (modality relevant quantity-0)) qClosure ∷
               arg (arg-info visible (modality relevant quantity-0)) qChadClosure ∷
               arg (arg-info visible (modality relevant quantity-0)) qRewrites ∷
               arg (arg-info visible (modality relevant quantity-0)) qMetatheory ∷ []))

open ReflectionAudit public

