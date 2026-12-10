{-# OPTIONS
--rewriting
--confluence-check
--no-eta-equality
--no-projection-like
--no-fast-reduce
--erased-funext
--erased-quotients
#-}

module CanonicalLearnerMonolith where

open import Agda.Primitive using (Level ; lzero ; lsuc ; _⊔_) public
open import Agda.Builtin.Equality.Rewrite public
open import Agda.Builtin.Sigma public using (Σ) renaming (_,_ to _Σ,_)
open import Agda.Builtin.String public using () renaming (String to ReflString)
-- These imports provide erased function extensionality and set quotients.
open import Agda.Builtin.Erased.Funext public
open import Agda.Builtin.Erased.Quotient public
open import Haskell.Prelude public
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
-- PART 0. CANTOR CONTINUITY: ERASED TYPE-TOPOLOGY COROLLARY INTERFACE
--
-- Target: TypeTopology.DecidabilityOfNonContinuity, Corollaries 4.5 and 4.6
-- (pinned source: martinescardo/TypeTopology, commit
-- 83a186e9297a49b650eb052951241ce819eb4604).
--
-- No TypeTopology import is added here. The imported results are represented
-- by explicit, globally postulated, erased theorem constants. Thus this block
-- records their exact interface; it does not claim a local proof of them.
-- Reflection below applies the theorem constants and Agda checks each term.
-- These propositions are not equality rewrite rules.
-- ============================================================================

CantorSequence : Set
CantorSequence = Nat -> Bool

CantorPrefixAgreement : Nat -> CantorSequence -> CantorSequence -> Set
CantorPrefixAgreement zero α β = ⊤
CantorPrefixAgreement (suc n) α β =
  (α zero ≡ β zero) ×
  CantorPrefixAgreement n (λ i -> α (suc i)) (λ i -> β (suc i))

CantorUniformlyContinuous :
  (CantorSequence -> Nat) -> Set
CantorUniformlyContinuous f =
  Σ Nat (λ n ->
    (α β : CantorSequence) ->
    CantorPrefixAgreement n α β ->
    f α ≡ f β)

-- Searchability is the TypeTopology Π-compactness predicate:
-- every Boolean predicate has a point whose truth forces universal truth.
CantorPiSearchable : Set
CantorPiSearchable =
  (p : CantorSequence -> Bool) ->
  Σ CantorSequence
    (λ α -> (p α ≡ True) -> (β : CantorSequence) -> p β ≡ True)

data DNCFalsehood : Set where

DNCNot : Set -> Set
DNCNot P = P -> DNCFalsehood

-- Function extensionality is Agda's global erased builtin (funext), enabled
-- by --erased-funext. No project-local extensionality interface is introduced.

-- Co-natural numbers as decreasing Boolean streams. Equality to the
-- all-True stream is the equality used by TypeTopology's WLPO statement.
record CantorNatInfinity : Set where
  no-eta-equality
  constructor MkCantorNatInfinity
  field
    coNatBits : Nat -> Bool
    @0 coNatMonotone :
      (n : Nat) -> coNatBits (suc n) ≡ True -> coNatBits n ≡ True

open CantorNatInfinity public

coNatInfinite : CantorNatInfinity
coNatInfinite =
  MkCantorNatInfinity (λ _ -> True) (λ _ _ -> refl)

isCoNatInfinite : CantorNatInfinity -> Set
isCoNatInfinite u = (n : Nat) -> coNatBits u n ≡ True

CantorWLPO : Set
CantorWLPO =
  (u : CantorNatInfinity) ->
  Either (u ≡ coNatInfinite) (DNCNot (u ≡ coNatInfinite))

-- Markov's Principle for decidable predicates over Nat.
MarkovPrinciple : Set₁
MarkovPrinciple =
  (P : Nat -> Set) ->
  ((n : Nat) -> Either (P n) (DNCNot (P n))) ->
  DNCNot (DNCNot (Σ Nat P)) ->
  Σ Nat P

postulate
  -- The three assumptions are global and erased; no module parameters hide
  -- the logical dependencies of the Cantor-space corollaries.
  @0 cantorPiSearchable : CantorPiSearchable
  @0 cantorNotWLPO : DNCNot CantorWLPO
  @0 cantorMarkovPrinciple : MarkovPrinciple

  -- Corollary 4.5: compactness + ¬WLPO yields only double-negated UC.
  @0 ttCantorCorollary45 :
    (@0 κ : CantorPiSearchable) ->
    (@0 nwlpo : DNCNot CantorWLPO) ->
    (f : CantorSequence -> Nat) ->
    DNCNot (DNCNot (CantorUniformlyContinuous f))

  -- Corollary 4.6: MP + ¬WLPO + compactness yields actual Σ-modulus UC.
  @0 ttCantorCorollary46 :
    (@0 mp : MarkovPrinciple) ->
    (@0 nwlpo : DNCNot CantorWLPO) ->
    (@0 κ : CantorPiSearchable) ->
    (f : CantorSequence -> Nat) ->
    CantorUniformlyContinuous f

private
  cantorVisibleRelevant : ArgInfo
  cantorVisibleRelevant =
    arg-info visible (modality relevant quantity-ω)

  cantorVisibleErased : ArgInfo
  cantorVisibleErased =
    arg-info visible (modality relevant quantity-0)

-- Reflected theorem application, not a global rewrite declaration.
macro
  reflectCantorDoubleNegatedUniformity : Term -> Term -> TC ⊤
  reflectCantorDoubleNegatedUniformity f hole =
    unify hole
      (def (quote ttCantorCorollary45)
        (arg cantorVisibleErased (def (quote cantorPiSearchable) []) ∷
         arg cantorVisibleErased (def (quote cantorNotWLPO) []) ∷
         arg cantorVisibleRelevant f ∷ []))

  reflectCantorUniformityWithMP : Term -> Term -> TC ⊤
  reflectCantorUniformityWithMP f hole =
    unify hole
      (def (quote ttCantorCorollary46)
        (arg cantorVisibleErased (def (quote cantorMarkovPrinciple) []) ∷
         arg cantorVisibleErased (def (quote cantorNotWLPO) []) ∷
         arg cantorVisibleErased (def (quote cantorPiSearchable) []) ∷
         arg cantorVisibleRelevant f ∷ []))

-- Erased smoke checks: each reflection result is kernel-checked against the
-- exact, respectively double-negated and strictly uniform, target type.
@0 reflectedCantorCorollary45Smoke :
  (f : CantorSequence -> Nat) ->
  DNCNot (DNCNot (CantorUniformlyContinuous f))
reflectedCantorCorollary45Smoke f =
  reflectCantorDoubleNegatedUniformity f

@0 reflectedCantorCorollary46Smoke :
  (f : CantorSequence -> Nat) ->
  CantorUniformlyContinuous f
reflectedCantorCorollary46Smoke f =
  reflectCantorUniformityWithMP f

{-# FOREIGN AGDA2HS
import qualified Data.Bits as Bits
import qualified Data.Int as Ints
import qualified Data.Word as Words
import qualified Prelude as RawPrelude
import qualified System.Random.Random123.Philox as Philox
#-}

-- ============================================================================
-- PART I. RUNTIME FFI PRIMITIVES & AFFINE PRODUCT (EXTRACTED BY AGDA2HS)
-- ============================================================================

postulate
  hsShiftR  : Int -> Int -> Int
  hsShiftL  : Int -> Int -> Int
  hsCountLeadingZeros : Int -> Int
  hsBangApp : ∀ {a b : Set} -> (a -> b) -> a -> b
  hsSeq     : ∀ {a b : Set} -> a -> b -> b
  dupInt    : Int -> (Int × Int)
  dupNat    : Nat -> (Nat × Nat)
  dupBool   : Bool -> (Bool × Bool)
  hsSelectInt : Bool -> Int -> Int -> Int
  hsAbsInt : Int -> Int
  hsMaxInt : Int -> Int -> Int
  libdivideS64BranchfreeGen : Int -> Int × Int
  libdivideS64BranchfreeDo : Int -> Int × Int -> Int
  philox4x32Ten : Int -> Int -> Int -> Int -> Int -> Int -> Int × (Int × (Int × Int))

  @0 dupIntSpec : ∀ x -> dupInt x ≡ (x , x)
  @0 dupNatSpec : ∀ n -> dupNat n ≡ (n , n)
  @0 dupBoolSpec : ∀ b -> dupBool b ≡ (b , b)

{-# COMPILE AGDA2HS hsShiftR  existing-class #-}
{-# COMPILE AGDA2HS hsShiftL  existing-class #-}
{-# COMPILE AGDA2HS hsCountLeadingZeros existing-class #-}
{-# COMPILE AGDA2HS hsBangApp existing-class #-}
{-# COMPILE AGDA2HS hsSeq     existing-class #-}
{-# COMPILE AGDA2HS dupInt    existing-class #-}
{-# COMPILE AGDA2HS dupNat    existing-class #-}
{-# COMPILE AGDA2HS dupBool   existing-class #-}
{-# COMPILE AGDA2HS hsSelectInt existing-class #-}
{-# COMPILE AGDA2HS hsAbsInt existing-class #-}
{-# COMPILE AGDA2HS hsMaxInt existing-class #-}
{-# COMPILE AGDA2HS libdivideS64BranchfreeGen existing-class #-}
{-# COMPILE AGDA2HS libdivideS64BranchfreeDo existing-class #-}
{-# COMPILE AGDA2HS philox4x32Ten existing-class #-}

{-# FOREIGN AGDA2HS
hsShiftR :: Int -> Int -> Int
hsShiftR = Bits.shiftR
hsShiftL :: Int -> Int -> Int
hsShiftL = Bits.shiftL
hsCountLeadingZeros :: Int -> Int
hsCountLeadingZeros = Bits.countLeadingZeros
hsBangApp :: (a -> b) -> a -> b
hsBangApp = (RawPrelude.$!)
hsSeq :: a -> b -> b
hsSeq = RawPrelude.seq
-- Haskell.Prelude.Int is the project's signed 64-bit Int abstraction.
-- Preserve this foreign primitive and its existing-class compile pragma.
dupInt :: Int -> (Int, Int)
dupInt x = (x, x)
dupNat :: Natural -> (Natural, Natural)
dupNat x = (x, x)
dupBool :: Bool -> (Bool, Bool)
dupBool x = (x, x)
hsSelectInt :: Bool -> Int -> Int -> Int
hsSelectInt b yes no =
  let mask = negate (fromEnum b)
  in (Bits..|.) ((Bits..&.) yes mask) ((Bits..&.) no (Bits.complement mask))
hsAbsInt :: Int -> Int
hsAbsInt x =
  let mask = Bits.shiftR x (Bits.finiteBitSize x - 1)
  in Bits.xor x mask - mask
hsMaxInt :: Int -> Int -> Int
hsMaxInt a b = hsSelectInt (a < b) b a

-- Random123 Philox4x32-10: the library's philox4 wrapper fixes ten rounds.
-- Key words and counter words are reduced modulo 2^32 by fromIntegral.
philox4x32Ten :: Int -> Int -> Int -> Int -> Int -> Int -> (Int, (Int, (Int, Int)))
philox4x32Ten key0 key1 counter0 counter1 counter2 counter3 =
  let key :: (Words.Word32, Words.Word32)
      key = (RawPrelude.fromIntegral key0, RawPrelude.fromIntegral key1)
      counter :: (Words.Word32, Words.Word32, Words.Word32, Words.Word32)
      counter =
        ( RawPrelude.fromIntegral counter0
        , RawPrelude.fromIntegral counter1
        , RawPrelude.fromIntegral counter2
        , RawPrelude.fromIntegral counter3
        )
      (r0, r1, r2, r3) = Philox.philox4 key counter
  in ( RawPrelude.fromIntegral r0
     , ( RawPrelude.fromIntegral r1
       , (RawPrelude.fromIntegral r2, RawPrelude.fromIntegral r3)
       )
     )

-- Signed high-half product, using four 32-bit limbs. All intermediate
-- operations have the same fixed-width wraparound semantics as libdivide.h.
libdivideMullhiS64 :: Int -> Int -> Int
libdivideMullhiS64 x y =
  let mask = 0xFFFFFFFF :: Words.Word64
      ux = RawPrelude.fromIntegral x :: Words.Word64
      uy = RawPrelude.fromIntegral y :: Words.Word64
      x0 = ux Bits..&. mask
      y0 = uy Bits..&. mask
      x1 = RawPrelude.fromIntegral
        (Bits.shiftR (RawPrelude.fromIntegral x :: Ints.Int64) 32) :: Ints.Int64
      y1 = RawPrelude.fromIntegral
        (Bits.shiftR (RawPrelude.fromIntegral y :: Ints.Int64) 32) :: Ints.Int64
      x0y0Hi = Bits.shiftR (x0 * y0) 32
      t = x1 * RawPrelude.fromIntegral y0 +
          RawPrelude.fromIntegral x0y0Hi
      w1 = RawPrelude.fromIntegral x0 * y1 +
           (t Bits..&. RawPrelude.fromIntegral mask)
      hi = x1 * y1 + Bits.shiftR t 32 + Bits.shiftR w1 32
  in RawPrelude.fromIntegral hi

-- One-time divider setup. This is the signed 64-bit branchfree generator:
-- power-of-two divisors use magic=0; all other divisors use the 65-bit
-- reciprocal construction and set ADD_MARKER. No quotient-time division.
libdivideS64BranchfreeGen :: Int -> (Int, Int)
libdivideS64BranchfreeGen divisor
  | divisor == 0 = RawPrelude.error "libdivide: divisor must be nonzero"
  | absD Bits..&. (absD - 1) == 0 =
      (0, floorLog Bits..|. negativeFlag)
  | otherwise =
      let exponent = floorLog + 63
          dividend = Bits.shiftL (1 :: RawPrelude.Integer) exponent
          (proposed, remainder) = RawPrelude.quotRem dividend absDInteger
          doubled = proposed * 2 +
            RawPrelude.fromIntegral (RawPrelude.fromEnum (remainder * 2 >= absDInteger))
          magicWord = RawPrelude.fromInteger (doubled + 1) :: Words.Word64
          magic = RawPrelude.fromIntegral magicWord :: Int
          more = floorLog Bits..|. 0x40 Bits..|. negativeFlag
      in (magic, more)
  where
    divisorInteger = RawPrelude.toInteger divisor
    absDInteger = RawPrelude.abs divisorInteger
    absD = RawPrelude.fromInteger absDInteger :: Words.Word64
    floorLog = 63 - Bits.countLeadingZeros absD
    negativeFlag = if divisor < 0 then 0x80 else 0

-- Branchfree quotient step, ported from libdivide_s64_branchfree_do.
-- The hot path contains only multiply-high, shifts, masks, and arithmetic.
libdivideS64BranchfreeDo :: Int -> (Int, Int) -> Int
libdivideS64BranchfreeDo numerator (magic, more) =
  let n = RawPrelude.fromIntegral numerator :: Ints.Int64
      shift = RawPrelude.fromIntegral (more Bits..&. 0x3F)
      sign8 = RawPrelude.fromIntegral more :: Ints.Int8
      sign = RawPrelude.fromIntegral (Bits.shiftR sign8 7) :: Ints.Int64
      q = RawPrelude.fromIntegral (libdivideMullhiS64 numerator magic) + n
      powerOfTwo = RawPrelude.fromIntegral (RawPrelude.fromEnum (magic == 0))
      bias = Bits.shiftL (1 :: Ints.Int64) shift - powerOfTwo
      qSign = Bits.shiftR q 63
      corrected = q + (qSign Bits..&. bias)
      shifted = Bits.shiftR corrected shift
      result = (Bits.xor shifted sign) - sign
  in RawPrelude.fromIntegral result
#-}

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
-- PART II. DEMARCATED METATHEORY MODULE (SYNTHETIC COMPUTING SMN + DEPENDENT CHOICE)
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

-- ============================================================================
-- PART III. ARBITRARY-ACTION AFFINE NN & ITERATIVE-CHAD KERNELS (AGDA2HS)
-- ============================================================================

withPair : ∀ {a : Set} -> (Int × Int) -> (Int -> Int -> a) -> a
withPair (x , y) k = k x y

split2 : ∀ {a : Set} -> Int -> (Int -> Int -> a) -> a
split2 x k = withPair (dupInt x) k

withNatPair : ∀ {a : Set} -> (Nat × Nat) -> (Nat -> Nat -> a) -> a
withNatPair (x , y) k = k x y

splitNat2 : ∀ {a : Set} -> Nat -> (Nat -> Nat -> a) -> a
splitNat2 x k = withNatPair (dupNat x) k

withBoolPair : ∀ {a : Set} -> (Bool × Bool) -> (Bool -> Bool -> a) -> a
withBoolPair (x , y) k = k x y

splitBool2 : ∀ {a : Set} -> Bool -> (Bool -> Bool -> a) -> a
splitBool2 x k = withBoolPair (dupBool x) k

{-# COMPILE AGDA2HS withNatPair #-}
{-# COMPILE AGDA2HS splitNat2 #-}
{-# COMPILE AGDA2HS withBoolPair #-}
{-# COMPILE AGDA2HS splitBool2 #-}

split3 : ∀ {a : Set} -> Int -> (Int -> Int -> Int -> a) -> a
split3 x k =
  split2 x (\ x0 x12 ->
    split2 x12 (\ x1 x2 -> k x0 x1 x2))

split4 : ∀ {a : Set} -> Int -> (Int -> Int -> Int -> Int -> a) -> a
split4 x k =
  split2 x (\ x01 x23 ->
    split2 x01 (\ x0 x1 ->
      split2 x23 (\ x2 x3 -> k x0 x1 x2 x3)))

split5 : ∀ {a : Set} -> Int -> (Int -> Int -> Int -> Int -> Int -> a) -> a
split5 x k =
  split2 x (\ x01 x24 ->
    split2 x01 (\ x0 x1 ->
      split3 x24 (\ x2 x3 x4 -> k x0 x1 x2 x3 x4)))

split6 : ∀ {a : Set} -> Int -> (Int -> Int -> Int -> Int -> Int -> Int -> a) -> a
split6 x k =
  split2 x (\ x02 x35 ->
    split3 x02 (\ x0 x1 x2 ->
      split3 x35 (\ x3 x4 x5 -> k x0 x1 x2 x3 x4 x5)))

split7 : ∀ {a : Set} -> Int -> (Int -> Int -> Int -> Int -> Int -> Int -> Int -> a) -> a
split7 x k =
  split2 x (\ x02 x36 ->
    split3 x02 (\ x0 x1 x2 ->
      split4 x36 (\ x3 x4 x5 x6 -> k x0 x1 x2 x3 x4 x5 x6)))

split8 : ∀ {a : Set} -> Int -> (Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> a) -> a
split8 x k =
  split2 x (\ x03 x47 ->
    split4 x03 (\ x0 x1 x2 x3 ->
      split4 x47 (\ x4 x5 x6 x7 -> k x0 x1 x2 x3 x4 x5 x6 x7)))

@0 split2Spec : ∀ {@0 a : Set} (x : Int) (k : Int -> Int -> a) -> split2 x k ≡ k x x
split2Spec x k = bendRwt (\ p -> withPair p k ≡ k x x) (eqSym (dupIntSpec x)) refl

@0 splitNat2Spec : ∀ {@0 a : Set} (x : Nat) (k : Nat -> Nat -> a) -> splitNat2 x k ≡ k x x
splitNat2Spec x k =
  bendRwt (\ p -> withNatPair p k ≡ k x x) (eqSym (dupNatSpec x)) refl

@0 splitBool2Spec : ∀ {@0 a : Set} (x : Bool) (k : Bool -> Bool -> a) -> splitBool2 x k ≡ k x x
splitBool2Spec x k =
  bendRwt (\ p -> withBoolPair p k ≡ k x x) (eqSym (dupBoolSpec x)) refl

{-# COMPILE AGDA2HS withPair #-}
{-# COMPILE AGDA2HS split2 #-}
{-# COMPILE AGDA2HS split3 #-}
{-# COMPILE AGDA2HS split4 #-}
{-# COMPILE AGDA2HS split5 #-}
{-# COMPILE AGDA2HS split6 #-}
{-# COMPILE AGDA2HS split7 #-}
{-# COMPILE AGDA2HS split8 #-}

record Hyper : Set where
  no-eta-equality; pattern
  constructor MkHyper
  field
    qOne qShift width nQuant horizon lrShift beta l2Keep eps lnEps ts5Pct gamma3 munchShift tempShift noisyShift : Int
open Hyper public

withHyper :
  ∀ {a : Set} -> Hyper ->
  (Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
   Int -> Int -> Int -> Int -> Int -> Int -> Int -> a) -> a
withHyper (MkHyper f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14) k =
  k f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14

{-# COMPILE AGDA2HS Hyper #-}
{-# COMPILE AGDA2HS withHyper #-}

champHyper : Hyper
champHyper = MkHyper 67108864 26 24 31 3 6 66437775 62914560 262144 16384 3355443 66109128 5 1 4

{-# COMPILE AGDA2HS champHyper #-}

record ParamState : Set where
  no-eta-equality; pattern
  constructor MkParam
  field
    pWeight pTrace pVel : Int
open ParamState public

withParam : ∀ {a : Set} -> ParamState -> (Int -> Int -> Int -> a) -> a
withParam (MkParam w e v) k = k w e v

{-# COMPILE AGDA2HS ParamState #-}
{-# COMPILE AGDA2HS withParam #-}

eqIntAff : Int -> Int -> Int
eqIntAff a b =
  split2 a (\ a0 a1 ->
    split2 b (\ b0 b1 ->
      hsSelectInt (a0 < b0) 0 (hsSelectInt (b1 < a1) 0 1)))

absAff : Int -> Int
absAff = hsAbsInt

monusAff : Int -> Int -> Int -> Int -> Int
monusAff a0 a1 b0 b1 = hsSelectInt (b0 < a0) (a1 - b1) 0

reluAff : Int -> Int -> Int
reluAff signInput magnitude = hsSelectInt (0 < signInput) magnitude 0

qmulAff : Int -> Int -> Int -> Int
qmulAff sh a b = hsShiftR (a * b) sh

data CotIndex : Set where
  CotIndexZero : CotIndex
  CotIndexSuc : CotIndex -> CotIndex

{-# COMPILE AGDA2HS CotIndex #-}

data CotExpr : Set where
  CotVar : CotIndex -> Int -> CotExpr
  CotAdd : CotExpr -> CotExpr -> CotExpr
  CotMul : CotExpr -> CotExpr -> CotExpr
  CotQmul : Int -> CotExpr -> CotExpr -> CotExpr

{-# COMPILE AGDA2HS CotExpr #-}

data CotTape : Set where
  TapeVar : CotIndex -> CotTape
  TapeAdd : CotTape -> CotTape -> CotTape
  TapeMul : CotTape -> CotTape -> Int -> Int -> CotTape
  TapeQmul : Int -> CotTape -> CotTape -> Int -> Int -> CotTape

{-# COMPILE AGDA2HS CotTape #-}

data CotFuel : Set where
  CotFuelZero : CotFuel
  CotFuelSuc : CotFuel -> CotFuel

{-# COMPILE AGDA2HS CotFuel #-}

cotFuelAdd : CotFuel -> CotFuel -> CotFuel
cotFuelAdd CotFuelZero b = b
cotFuelAdd (CotFuelSuc a) b = CotFuelSuc (cotFuelAdd a b)

{-# COMPILE AGDA2HS cotFuelAdd #-}

-- Forward construction returns tape, exact worklist fuel, and primal value
-- as one affine package.
data CotTapeResult : Set where
  MkCotTapeResult : CotTape -> CotFuel -> Int -> CotTapeResult

{-# COMPILE AGDA2HS CotTapeResult #-}

withCotTapeResult :
  ∀ {a : Set} -> CotTapeResult -> (CotTape -> CotFuel -> Int -> a) -> a
withCotTapeResult (MkCotTapeResult tape size value) k = k tape size value

{-# COMPILE AGDA2HS withCotTapeResult #-}

cotTape : CotExpr -> CotTapeResult
cotTape (CotVar i value) =
  MkCotTapeResult (TapeVar i) (CotFuelSuc CotFuelZero) value
cotTape (CotAdd l r) =
  withCotTapeResult (cotTape l) (\ left leftSize leftValue ->
    withCotTapeResult (cotTape r) (\ right rightSize rightValue ->
      MkCotTapeResult
        (TapeAdd left right)
        (CotFuelSuc (cotFuelAdd leftSize rightSize))
        (leftValue + rightValue)))
cotTape (CotMul l r) =
  withCotTapeResult (cotTape l) (\ left leftSize leftValue ->
    withCotTapeResult (cotTape r) (\ right rightSize rightValue ->
      split2 leftValue (\ leftValueForTape leftValueForProduct ->
        split2 rightValue (\ rightValueForTape rightValueForProduct ->
          MkCotTapeResult
            (TapeMul left right leftValueForTape rightValueForTape)
            (CotFuelSuc (cotFuelAdd leftSize rightSize))
            (leftValueForProduct * rightValueForProduct)))))
cotTape (CotQmul sh l r) =
  withCotTapeResult (cotTape l) (\ left leftSize leftValue ->
    withCotTapeResult (cotTape r) (\ right rightSize rightValue ->
      split2 leftValue (\ leftValueForTape leftValueForProduct ->
        split2 rightValue (\ rightValueForTape rightValueForProduct ->
          MkCotTapeResult
            (TapeQmul sh left right leftValueForTape rightValueForTape)
            (CotFuelSuc (cotFuelAdd leftSize rightSize))
            (qmulAff sh leftValueForProduct rightValueForProduct)))))

{-# COMPILE AGDA2HS cotTape #-}

cotZeros : List Int -> List Int
cotZeros [] = []
cotZeros (_ ∷ xs) = 0 ∷ cotZeros xs

{-# COMPILE AGDA2HS cotZeros #-}

cotangentAccumulate : CotIndex -> Int -> List Int -> List Int
cotangentAccumulate _ _ [] = []
cotangentAccumulate CotIndexZero dy (x ∷ xs) = (x + dy) ∷ xs
cotangentAccumulate (CotIndexSuc i) dy (x ∷ xs) =
  x ∷ cotangentAccumulate i dy xs

{-# COMPILE AGDA2HS cotangentAccumulate #-}

cotangentWorklist : CotFuel -> List Int -> List (CotTape × Int) -> List Int
cotangentWorklist CotFuelZero acc _ = acc
cotangentWorklist (CotFuelSuc fuel) acc [] = acc
cotangentWorklist (CotFuelSuc fuel) acc ((TapeVar i , dy) ∷ work) =
  cotangentWorklist fuel (cotangentAccumulate i dy acc) work
cotangentWorklist (CotFuelSuc fuel) acc ((TapeAdd l r , dy) ∷ work) =
  split2 dy (\ dy0 dy1 ->
    cotangentWorklist fuel acc ((l , dy0) ∷ (r , dy1) ∷ work))
cotangentWorklist (CotFuelSuc fuel) acc ((TapeMul l r leftValue rightValue , dy) ∷ work) =
  split2 dy (\ dy0 dy1 ->
    cotangentWorklist fuel acc
      ((l , dy0 * rightValue) ∷ (r , dy1 * leftValue) ∷ work))
cotangentWorklist (CotFuelSuc fuel) acc ((TapeQmul sh l r leftValue rightValue , dy) ∷ work) =
  split2 dy (\ dy0 dy1 ->
    cotangentWorklist fuel acc
      ((l , qmulAff sh dy0 rightValue) ∷ (r , qmulAff sh dy1 leftValue) ∷ work))

{-# COMPILE AGDA2HS cotangentWorklist #-}

iterativeCotangents : CotExpr -> List Int -> Int -> List Int
iterativeCotangents expression zeroShape seed =
  withCotTapeResult (cotTape expression) (\ tape size _ ->
    cotangentWorklist size (cotZeros zeroShape) ((tape , seed) ∷ []))

{-# COMPILE AGDA2HS iterativeCotangents #-}

cotangentFour : List Int -> Int × (Int × (Int × Int))
cotangentFour (a ∷ b ∷ c ∷ d ∷ _) = (a , (b , (c , d)))
cotangentFour _ = (0 , (0 , (0 , 0)))

withCotangentFour :
  Int × (Int × (Int × Int)) ->
  (Int -> Int -> Int -> Int -> a) -> a
withCotangentFour (a , (b , (c , d))) k = k a b c d

{-# COMPILE AGDA2HS cotangentFour #-}
{-# COMPILE AGDA2HS withCotangentFour #-}

-- One minLSTM transition is c' = f*c + i*g. CHAD returns cotangents
-- for the forget gate, previous state, input gate, and candidate.
minLstmStepCotangents :
  Int -> Int -> Int -> Int -> Int -> Int ->
  AffPair (Int × (Int × Int)) Int
minLstmStepCotangents sh forget previous input candidate dy =
  withCotangentFour
    (cotangentFour
      (iterativeCotangents
        (CotAdd
          (CotQmul sh (CotVar CotIndexZero forget)
                    (CotVar (CotIndexSuc CotIndexZero) previous))
          (CotQmul sh (CotVar (CotIndexSuc (CotIndexSuc CotIndexZero)) input)
                    (CotVar (CotIndexSuc (CotIndexSuc (CotIndexSuc CotIndexZero))) candidate)))
        (0 ∷ 0 ∷ 0 ∷ 0 ∷ []) dy))
    (\ dForget dPrevious dInput dCandidate ->
      MkAffPair (dForget , (dPrevious , dInput)) dCandidate)

{-# COMPILE AGDA2HS minLstmStepCotangents #-}

data MinLstmStep : Set where
  MkMinLstmStep : Int -> Int -> Int -> MinLstmStep

{-# COMPILE AGDA2HS MinLstmStep #-}

cotIndexForget : Nat -> CotIndex
cotIndexForget zero = CotIndexSuc CotIndexZero
cotIndexForget (suc n) =
  CotIndexSuc (CotIndexSuc (CotIndexSuc (cotIndexForget n)))

cotIndexInput : Nat -> CotIndex
cotIndexInput n = CotIndexSuc (cotIndexForget n)

cotIndexCandidate : Nat -> CotIndex
cotIndexCandidate n = CotIndexSuc (cotIndexInput n)

cotStepCount : List MinLstmStep -> Nat
cotStepCount [] = zero
cotStepCount (_ ∷ steps) = suc (cotStepCount steps)

cotSequenceShape : Nat -> List Int
cotSequenceShape zero = 0 ∷ []
cotSequenceShape (suc n) = 0 ∷ 0 ∷ 0 ∷ cotSequenceShape n

minLstmSequenceExpr : Int -> Nat -> CotExpr -> List MinLstmStep -> CotExpr
minLstmSequenceExpr _ _ stateExpr [] = stateExpr
minLstmSequenceExpr sh n stateExpr (MkMinLstmStep forget input candidate ∷ steps) =
  minLstmSequenceExpr sh (suc n)
    (CotAdd
      (CotQmul sh (CotVar (cotIndexForget n) forget) stateExpr)
      (CotQmul sh (CotVar (cotIndexInput n) input)
                (CotVar (cotIndexCandidate n) candidate)))
    steps

-- The initial state occupies cotangent index 0. Every chronological step
-- allocates three more variables: forget coefficient, input coefficient,
-- and candidate. Reverse accumulation therefore carries state cotangents
-- across the entire sequence without a handwritten BPTT recursion.
minLstmSequenceCotangents : Int -> List MinLstmStep -> Int -> List Int
minLstmSequenceCotangents sh steps seed =
  iterativeCotangents
    (minLstmSequenceExpr sh zero (CotVar CotIndexZero 0) steps)
    (cotZeros (cotSequenceShape (cotStepCount steps)))
    seed

{-# COMPILE AGDA2HS minLstmSequenceCotangents #-}

appendMinLstmSteps : List MinLstmStep -> List MinLstmStep -> List MinLstmStep
appendMinLstmSteps [] ys = ys
appendMinLstmSteps (x ∷ xs) ys = x ∷ appendMinLstmSteps xs ys

{-# COMPILE AGDA2HS appendMinLstmSteps #-}

applyMinLstmStep : MinLstmStep -> Int -> Int
applyMinLstmStep (MkMinLstmStep forget input candidate) previous =
  qmulAff 26 forget previous + qmulAff 26 input candidate

applyMinLstmSteps : List MinLstmStep -> Int -> Int
applyMinLstmSteps [] previous = previous
applyMinLstmSteps (step ∷ steps) previous =
  applyMinLstmSteps steps (applyMinLstmStep step previous)

{-# COMPILE AGDA2HS applyMinLstmStep #-}
{-# COMPILE AGDA2HS applyMinLstmSteps #-}

cotangentPair : List Int -> Int × Int
cotangentPair [] = (0 , 0)
cotangentPair (x ∷ []) = (x , 0)
cotangentPair (x ∷ y ∷ _) = (x , y)

{-# COMPILE AGDA2HS cotangentPair #-}

-- The worklist accumulates both product-rule paths at one shared variable.
@0 iterativeChadMulFanoutRegression :
  cotangentWorklist (CotFuelSuc (CotFuelSuc (CotFuelSuc CotFuelZero))) (0 ∷ [])
    ((TapeMul (TapeVar CotIndexZero) (TapeVar CotIndexZero) 3 3 , 1) ∷ []) ≡ (6 ∷ [])
iterativeChadMulFanoutRegression =
  bendRwt
    (\ p ->
      withPair p
        (\ dy0 dy1 ->
          cotangentWorklist (CotFuelSuc (CotFuelSuc CotFuelZero)) (0 ∷ [])
            ((TapeVar CotIndexZero , dy0 * 3) ∷ (TapeVar CotIndexZero , dy1 * 3) ∷ []))
      ≡ (6 ∷ []))
    (eqSym (dupIntSpec 1))
    refl

-- The Q26 product node must also propagate both paths when its operands alias.
-- Keep the expected scaled terms symbolic: qmulAff is backed by the extracted
-- fixed-point shift primitive, so Agda proves accumulation without assuming
-- a host-level shift implementation during typechecking.
@0 iterativeChadQmulFanoutRegression :
  (sh : Int) ->
  cotangentWorklist
    (CotFuelSuc (CotFuelSuc (CotFuelSuc CotFuelZero)))
    (0 ∷ [])
    ((TapeQmul sh (TapeVar CotIndexZero) (TapeVar CotIndexZero) 3 3 , 1) ∷ [])
    ≡ ((qmulAff sh 1 3 + qmulAff sh 1 3) ∷ [])
iterativeChadQmulFanoutRegression sh =
  bendRwt
    (\ p ->
      withPair p
        (\ dy0 dy1 ->
          cotangentWorklist (CotFuelSuc (CotFuelSuc CotFuelZero)) (0 ∷ [])
            ((TapeVar CotIndexZero , qmulAff sh dy0 3)
             ∷ (TapeVar CotIndexZero , qmulAff sh dy1 3) ∷ []))
      ≡ ((0 + qmulAff sh 1 3 + qmulAff sh 1 3) ∷ []))
    (eqSym (dupIntSpec 1))
    refl


whbfPairAff : Int -> Int -> Int -> Int -> (Int × Int)
whbfPairAff x0a x1a x0b x1b = (hsShiftR (x0a + x1a) 1 , hsShiftR (x0b - x1b) 1)

qm4Aff : Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int
qm4Aff q1a q1b q1c q1d q1e x0 x1 x2 x3 x4 _ x6 =
  let ax0 = absAff x0
      ax1 = absAff x2
      d0  = hsSelectInt (ax0 < q1a) (absAff x1) q1b - q1c
      d1  = hsSelectInt (ax1 < q1d) (absAff x3) q1e - 67108864
      sq  = hsShiftR (d0 * d1) 27
  in split2 x4 (\ x4a x4b ->
       let sign = hsSelectInt (0 < x4a) (0 - 1) 1
           bias = hsSelectInt (0 < x4b) 67108864 x6
       in bias + sign * sq)

qm4GeLUAff : Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int
qm4GeLUAff q1a q1b q1c q1d q1e sh x0 x1 x2 x3 x4 x5 x6 =
  qmulAff sh x0 (qm4Aff q1a q1b q1c q1d q1e x1 x2 x3 x4 x5 x6 0)

-- Positive-domain bit length via GHC's primitive integral CLZ instance.
-- All callers normalize the argument to at least one.
bitLenPos62Aff : Int -> Int
bitLenPos62Aff d = 64 - hsCountLeadingZeros (hsMaxInt d 1)

-- Typed Agda surface for the branchfree signed-64 libdivide path.
-- The registered rewrite makes the generator/do expansion part of Agda's
-- conversion relation; the extracted function is the same exact expression.
-- Divisor setup may branch; the per-numerator do operation is branchfree.
-- Division by zero and INT64_MIN / -1 remain outside the C contract.
libdivideS64ScaledAff : Int -> Int -> Int -> Int
libdivideS64ScaledAff numerator scale divisor =
  libdivideS64BranchfreeDo
    (hsShiftL numerator scale)
    (libdivideS64BranchfreeGen divisor)

libdivideS64ScaledAffRule :
  (numerator scale divisor : Int) ->
  libdivideS64ScaledAff numerator scale divisor ≡
  libdivideS64BranchfreeDo
    (hsShiftL numerator scale)
    (libdivideS64BranchfreeGen divisor)
libdivideS64ScaledAffRule _ _ _ = refl

{-# REWRITE libdivideS64ScaledAffRule #-}



@0 reflectedLibdivideS64Smoke :
  (numerator scale divisor : Int) -> Int
reflectedLibdivideS64Smoke numerator scale divisor =
  libdivideS64ScaledAff numerator scale divisor

invSqrtStep30Aff : Int -> Int -> Int
invSqrtStep30Aff m y =
  split3 y (\ y0 y1 y2 ->
    let y2q = hsShiftR (y0 * y1) 30
        my2 = hsShiftR (m * y2q) 30
    in hsShiftR (y2 * (hsShiftL 3 30 - my2)) 31)

invSqrtClzNrAff : Int -> Int -> Int
invSqrtClzNrAff sh xQ26 =
  split2 (hsMaxInt xQ26 1) (\ x0 x1 ->
    split2 sh (\ sh0 sh1 ->
      let eEven = hsShiftL (hsShiftR ((bitLenPos62Aff x0 - 1 - sh0) + 1) 1) 1
      in split2 eEven (\ ee0 ee1 ->
           split3 (4 - ee0) (\ sft0 sft1 sft2 ->
             split2 x1 (\ x1a x1b ->
               let m = hsSelectInt (sft0 < 0) (hsShiftR x1a (hsMaxInt (0 - sft1) 0)) (hsShiftL x1b (hsMaxInt sft2 0))
               in split6 m (\ m0 m1 m2 m3 m4 m5 ->
                    let y0 = hsShiftL 3 29 - hsShiftR m0 1
                        y1 = invSqrtStep30Aff m1 y0
                        y2 = invSqrtStep30Aff m2 y1
                        y3 = invSqrtStep30Aff m3 y2
                        y4 = invSqrtStep30Aff m4 y3
                        y5 = invSqrtStep30Aff m5 y4
                    in split3 (4 + hsShiftR ee1 1 + (26 - sh1)) (\ r0 r1 r2 ->
                         split2 y5 (\ ya yb ->
                           hsSelectInt (r0 < 0) (hsShiftL ya (hsMaxInt (0 - r1) 0)) (hsShiftR yb (hsMaxInt r2 0))))))))))

qm4Same : Int -> Int -> Int
qm4Same q1 v6 =
  split5 q1 (\ q1a q1b q1c q1d q1e ->
    split6 v6 (\ a b c d e f ->
      qm4Aff q1a q1b q1c q1d q1e a b c d e f 0))

qtanhSame : Int -> Int -> Int
qtanhSame q1 v6 =
  split2 q1 (\ q1m q1s ->
    hsShiftL (qm4Same q1m v6) 1 - q1s)

qm4GeLUSame : Int -> Int -> Int -> Int
qm4GeLUSame q1 s v7 =
  split5 q1 (\ q1a q1b q1c q1d q1e ->
    split7 v7 (\ a b c d e f g ->
      qm4GeLUAff q1a q1b q1c q1d q1e s a b c d e f g))

qm4GeLUDerivSame : Int -> Int -> Int -> Int
qm4GeLUDerivSame q1 sh z =
  split2 q1 (\ q1a q1b ->
    split4 z (\ z0 z1 z2 z3 ->
      split2 q1b (\ q1c q1d ->
        qm4Same q1a z0 + qmulAff sh z1 (monusAff q1c q1d (absAff z2) (absAff z3)))))

qcosPiAff : Int -> Int -> Int -> Int
qcosPiAff q1 tauQ26 idxInt =
  split4 q1 (\ q1a q1b q1c q1d ->
    split2 (tauQ26 * idxInt) (\ raw0 raw1 ->
      let u = raw0 - hsShiftL (hsShiftR raw1 27) 27
      in split3 u (\ u0 u1 u2 ->
           let uFold = hsSelectInt (u0 < q1a) u1 (hsShiftL q1b 1 - u2)
               cRaw  = 0 - qtanhSame q1c (hsShiftL uFold 1 - q1d)
           in split3 cRaw (\ c0 c1 c2 ->
                qmulAff 26 52009370 c0 + qmulAff 26 15099494 (qmulAff 26 c1 (absAff c2))))))


coupledL2PairAff : Int -> Int -> Int -> Int -> AffPair (Int × Int) Int
coupledL2PairAff sh eps x0 x1 =
  split2 sh (\ sh0 sh1 ->
    split2 sh0 (\ sh0a sh0b ->
      split3 x0 (\ x0a x0b x0c ->
        split3 x1 (\ x1a x1b x1c ->
          let n2 = qmulAff sh0a x0a x0b + qmulAff sh0b x1a x1b + eps
          in split3 (invSqrtClzNrAff 26 n2) (\ inv0 inv1 inv2 ->
               split2 sh1 (\ sh1a sh1b ->
                 MkAffPair
                   (qmulAff sh1a x0c inv0 , qmulAff sh1b x1c inv1)
                   inv2))))))

qlogUnitAff : Int -> Int -> Int -> Int
qlogUnitAff q1 pQ26 lnEps =
  split2 q1 (\ q1a q1b ->
    split2 (hsMaxInt pQ26 lnEps) (\ pc0 pc1 ->
      let pUnit = hsSelectInt (pc0 < q1a) pc1 q1b
      in split2 pUnit (\ pu0 pu1 ->
           let k = (bitLenPos62Aff pu0 - 1) - 26
           in split4 k (\ k0 k1 k2 k3 ->
                split2 pu1 (\ pu1a pu1b ->
                  let m = hsSelectInt (k0 < 0) (hsShiftL pu1a (hsMaxInt (0 - k1) 0)) (hsShiftR pu1b (hsMaxInt k2 0))
                  in split2 m (\ ma mb ->
                       let t = libdivideS64ScaledAff (ma - 67108864) 26 (mb + 67108864)
                       in split4 t (\ t0 t1 t2 t3 ->
                            let tSq = qmulAff 26 t0 t1
                            in split2 tSq (\ t2a t2b ->
                                 let tCub = qmulAff 26 t2 t2a
                                 in split2 tCub (\ t3a t3b ->
                                      let t5  = qmulAff 26 t3a t2b
                                          lnM = hsShiftL (t3 + qmulAff 26 t3b 22369621 + qmulAff 26 t5 13421773) 1
                                      in k3 * 46516244 + lnM)))))))))

listMaxAff : Int -> List Int -> AffPair Int (List Int)
listMaxAff m [] = MkAffPair m []
listMaxAff m (q ∷ qs) =
  split2 q (\ q0 q1 ->
    withAffPair (listMaxAff (hsMaxInt m q0) qs) (\ mx rest ->
      MkAffPair mx (q1 ∷ rest)))

quantmoid4UnnormPairsAff : Int -> Int -> Int -> Int -> List Int -> AffPair Int (List (AffPair Int Int))
quantmoid4UnnormPairsAff _ _ _ _ [] = MkAffPair 0 []
quantmoid4UnnormPairsAff q1 tempSh lnEps m (q ∷ qs) =
  split3 q1 (\ q1a q1b q1c ->
    split2 tempSh (\ ts0 ts1 ->
      split2 lnEps (\ le0 le1 ->
        split2 m (\ m0 m1 ->
          split2 q (\ qa qb ->
            let d = hsShiftL (qa - m0) ts0 + hsShiftR q1a 1
                w = hsMaxInt (qm4Same q1b d) le0
            in split2 w (\ w0 w1 ->
                 withAffPair (quantmoid4UnnormPairsAff q1c ts1 le1 m1 qs) (\ zRest pairs ->
                   MkAffPair (w0 + zRest) (MkAffPair qb w1 ∷ pairs))))))))

quantmoid4SoftStepAff :
  Int -> Int -> Int -> Int -> Int -> Int ->
  List (AffPair Int Int) -> AffPair Int (AffPair Int Int)
quantmoid4SoftStepAff _ _ _ _ _ _ [] = MkAffPair 0 (MkAffPair 0 0)
quantmoid4SoftStepAff cur actIdx q1 lnEps z munchSh (qw ∷ rest) =
  withAffPair qw (\ q w ->
    split2 cur (\ c0 c1 ->
      split2 actIdx (\ i0 i1 ->
        split2 q1 (\ q1a q1b ->
          split2 lnEps (\ le0 le1 ->
            split2 z (\ z0 z1 ->
              split2 munchSh (\ ms0 ms1 ->
                let piA = libdivideS64ScaledAff w 26 z0
                in split2 piA (\ pi0 pi1 ->
                     let lpA = qlogUnitAff q1a pi0 le0
                     in split2 lpA (\ lp0 lp1 ->
                          split2 q (\ q0 q1v ->
                            let isMe  = eqIntAff c0 i0
                                vTerm = qmulAff 26 pi1 (q0 - hsShiftR lp0 ms0)
                            in split2 isMe (\ mA mB ->
                                 let qSel  = hsSelectInt (0 < mA) q1v 0
                                     lpSel = hsSelectInt (0 < mB) lp1 0
                                 in withAffPair (quantmoid4SoftStepAff (c1 + 1) i1 q1b le1 z1 ms1 rest) (\ qRest lpVRest ->
                                      withAffPair lpVRest (\ lpRest vRest ->
                                        MkAffPair (qSel + qRest) (MkAffPair (lpSel + lpRest) (vTerm + vRest)))))))))))))))

quantmoid4SoftEvalAff : Int -> Int -> Int -> Int -> Int -> List Int -> AffPair Int (AffPair Int Int)
quantmoid4SoftEvalAff _ _ _ _ _ [] = MkAffPair 0 (MkAffPair 0 0)
quantmoid4SoftEvalAff actIdx q1 tempSh lnEps munchSh (q ∷ qs) =
  split2 q (\ q0 q1v ->
    withAffPair (listMaxAff q0 qs) (\ m qsClean ->
      split2 q1 (\ q1a q1b ->
        split2 lnEps (\ le0 le1 ->
          withAffPair (quantmoid4UnnormPairsAff q1a tempSh le0 m (q1v ∷ qsClean)) (\ z pairs ->
            quantmoid4SoftStepAff 0 actIdx q1b le1 z munchSh pairs)))))

data DuelingRes : Set where
  MkDuelingRes : Int -> Int -> Int -> Int -> List Int -> List ParamState -> DuelingRes

withDuelingRes :
  ∀ {a : Set} -> DuelingRes ->
  (Int -> Int -> Int -> Int -> List Int -> List ParamState -> a) -> a
withDuelingRes (MkDuelingRes cnt totSum wSum wAct qs ps) k =
  k cnt totSum wSum wAct qs ps

{-# COMPILE AGDA2HS DuelingRes #-}
{-# COMPILE AGDA2HS withDuelingRes #-}

duelingAdvSumAff : Int -> Int -> Int -> List ParamState -> DuelingRes
duelingAdvSumAff _ _ _ [] = MkDuelingRes 0 0 0 0 [] []
duelingAdvSumAff cur actIdx hIqn (p ∷ ps) =
  withParam p (\ w e v ->
    split2 cur (\ c0 c1 ->
      split2 actIdx (\ i0 i1 ->
        split2 hIqn (\ h0 h1 ->
          split4 w (\ w0 w1 w2 w3 ->
            let rawA = qmulAff 26 w0 h0
                isMe = eqIntAff c0 i0
                myW  = hsSelectInt (0 < isMe) w1 0
            in split2 rawA (\ r0 r1 ->
                 withDuelingRes (duelingAdvSumAff (c1 + 1) i1 h1 ps) (\ totCnt totSum wSum wActRest qs pOut ->
                   MkDuelingRes (totCnt + 1) (r0 + totSum) (w2 + wSum) (myW + wActRest) (r1 ∷ qs) (MkParam w3 e v ∷ pOut))))))))

duelingCenterAff : Int -> Int -> List Int -> List Int
duelingCenterAff _ _ [] = []
duelingCenterAff vEst aMean (r ∷ rs) =
  split2 vEst (\ v0 v1 ->
    split2 aMean (\ m0 m1 ->
      (v0 + r - m0) ∷ duelingCenterAff v1 m1 rs))

minLstmMonoidComposeAff : Int -> Int -> Int -> Int -> Int -> (Int × Int)
minLstmMonoidComposeAff sh a1 b1 a2 b2 =
  split2 sh (\ sh0 sh1 ->
    split2 a2 (\ a2a a2b ->
      (qmulAff sh0 a2a a1 , qmulAff sh1 a2b b1 + b2)))

minLstmApplyMonoidAff : Int -> Int -> Int -> Int -> Int
minLstmApplyMonoidAff sh aMon bMon cPrev =
  qmulAff sh aMon cPrev + bMon

pullMulAff : Int -> Int -> Int -> Int -> (Int × Int)
pullMulAff sh dy a b =
  split2 sh (\ sh0 sh1 ->
    withPair
      (cotangentPair
        (iterativeCotangents
          (CotMul (CotVar CotIndexZero a)
                  (CotVar (CotIndexSuc CotIndexZero) b))
          (0 ∷ 0 ∷ []) dy))
      (\ da db -> (qmulAff sh0 da 1 , qmulAff sh1 db 1)))

pullMulArg0Aff : Int -> Int -> Int -> Int
pullMulArg0Aff sh dy rhs =
  withPair (pullMulAff sh dy 0 rhs) (\ da _ -> da)

{-# COMPILE AGDA2HS pullMulArg0Aff #-}



pullQm4Aff : Int -> Int -> Int -> Int -> Int -> Int -> Int
pullQm4Aff sh q1a q1b dy z0 z1 =
  qmulAff sh dy (monusAff q1a q1b (absAff z0) (absAff z1))

-- 2024 minLSTM candidate activation: g(x) = x + 1/2 for x >= 0,
-- otherwise sigmoid(x). Q26 sigmoid uses the existing quantmoid4 kernel.
minLstmCandidateAff : Int -> Int -> Int
minLstmCandidateAff q1 x =
  hsSelectInt (x < 0) (qm4Same q1 x) (x + 33554432)

minLstmCandidatePullAff : Int -> Int -> Int -> Int -> Int
minLstmCandidatePullAff q1 sh dy x =
  split2 q1 (\ q1a q1b ->
    split2 x (\ x0 x1 ->
      hsSelectInt (x0 < 0) (pullQm4Aff sh q1a q1b dy x0 x1) dy))

pullMinLstmGateAff : Int -> Int -> Int -> Int -> Int
pullMinLstmGateAff q1 sh dy pre =
  split2 q1 (\ q1a q1b ->
    split2 pre (\ pre0 pre1 ->
      pullQm4Aff sh q1a q1b dy pre0 pre1))

pullTanh2Aff : Int -> Int -> Int -> Int -> Int -> Int -> Int
pullTanh2Aff sh q1a q1b dy cp0 cp1 =
  hsShiftL (pullQm4Aff sh q1a q1b dy cp0 cp1) 1

pullHuberPinAff : Int -> Int -> Int -> Int -> Int -> Int
pullHuberPinAff sh ts5Pct td tau omTau =
  split3 td (\ td0 td1 td2 ->
    split2 (hsSelectInt (0 < td0) tau (0 - omTau)) (\ pin0 pin1 ->
      hsSelectInt (absAff td1 < ts5Pct) (qmulAff sh pin0 (absAff td2 * 20)) pin1))

pullCoupledL2PairAff : Int -> Int -> Int -> Int -> Int -> Int -> (Int × Int)
pullCoupledL2PairAff sh d0 d1 na nb inv =
  split2 sh (\ sh0 sh1 ->
    split2 sh0 (\ sh0a sh0b ->
      split2 sh1 (\ sh1a sh1b ->
        split2 d0 (\ d0a d0b ->
          split2 d1 (\ d1a d1b ->
            split2 na (\ na0 na1 ->
              split2 nb (\ nb0 nb1 ->
                split2 inv (\ inv0 inv1 ->
                  let dot = qmulAff sh0a na0 d0a + qmulAff sh0b nb0 d1a
                  in split2 dot (\ dot0 dot1 ->
                       let da = qmulAff sh1a inv0 (d0b - qmulAff 26 na1 dot0)
                           db = qmulAff sh1b inv1 (d1b - qmulAff 26 nb1 dot1)
                       in (da , db))))))))))

munchBonusAff : Int -> Int -> Int
munchBonusAff lpAct munchSh =
  hsMaxInt (hsShiftR lpAct munchSh) (0 - 67108864)

streamStepParamAff :
  Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
  ParamState -> Int -> Int ->
  @0 (optCtx ⊢ :- (○ (↓ (↑ 𝟙)))) ->
  ParamState
streamStepParamAff s0 s1 s2 s3 gammaLam betaQ l2Decay lr eps (MkParam w e v) grad delta _ =
  split2 s1 (\ s1a s1b ->
    split2 s2 (\ s2a s2b ->
      split2 s3 (\ s3a s3b ->
        split2 delta (\ d0 _ ->
          split2 w (\ wDecay wUpd ->
            let eNext = qmulAff s1a gammaLam e + grad
            in split2 eNext (\ eA eB ->
                 let deltaE = qmulAff s2a d0 eA
                 in split2 deltaE (\ de0 de1 ->
                      let vNext = hsMaxInt (qmulAff s1b betaQ v) (absAff de0)
                      in split2 vNext (\ vDen vState ->
                           let denom = hsMaxInt (vDen + eps) 1
                               normG = libdivideS64ScaledAff de1 s0 denom
                           in split2 lr (\ lrA lrB ->
                                let decay = qmulAff s3b lrA (qmulAff s3a l2Decay wDecay)
                                    wNext = (wUpd - decay) + qmulAff s2b lrB normG
                                in split2 wNext (\ wSeq wOut ->
                                     hsSeq wSeq (MkParam wOut eB vState)))))))))))

stepActionHeadsAff :
  Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
  List ParamState -> List ParamState
stepActionHeadsAff _ _ _ _ _ _ _ _ _ _ _ [] = []
stepActionHeadsAff cur idx totCnt sm gl b d lr iv gAw dk (p ∷ ps) =
  split2 cur (\ c0 c1 ->
    split2 idx (\ i0 i1 ->
      split2 totCnt (\ n0 n1 ->
        split2 sm (\ sm0 sm1 ->
          split2 gl (\ gl0 gl1 ->
            split2 b (\ b0 b1 ->
              split2 d (\ d0 d1 ->
                split2 lr (\ lr0 lr1 ->
                  split2 iv (\ iv0 iv1 ->
                    split2 gAw (\ g0 g1 ->
                      split2 dk (\ dk0 dk1 ->
                        let invA = libdivideS64ScaledAff 67108864 26 (n0 * 67108864)
                            isMe = eqIntAff c0 i0
                        in split2 g0 (\ g0a g0b ->
                             split2 invA (\ ia0 ia1 ->
                               let gPos = qmulAff 26 g0a (67108864 - ia0)
                                   gNeg = 0 - qmulAff 26 g0b ia1
                                   gUse = hsSelectInt (0 < isMe) gPos gNeg
                                   pNew = streamStepParamAff sm0 26 26 26 gl0 b0 d0 lr0 iv0 p gUse dk0 optCert
                               in pNew ∷ stepActionHeadsAff (c1 + 1) i1 n1 sm1 gl1 b1 d1 lr1 iv1 g1 dk1 ps)))))))))))))

data CellAct : Set where
  MkCellAct :
    Int -> Int -> Int -> Int -> Int -> Int ->
    Int -> Int -> Int -> Int -> Int -> Int ->
    CellAct

withCellAct :
  ∀ {a : Set} -> CellAct ->
  (Int -> Int -> Int -> Int -> Int -> Int ->
   Int -> Int -> Int -> Int -> Int -> Int -> a) -> a
withCellAct
  (MkCellAct x0 x1 f0 candidateInput candidatePre candidate
     inputPre forgetPre gateDenom forgetNorm inputNorm previous) k =
  k x0 x1 f0 candidateInput candidatePre candidate
    inputPre forgetPre gateDenom forgetNorm inputNorm previous

{-# COMPILE AGDA2HS CellAct #-}
{-# COMPILE AGDA2HS withCellAct #-}

-- 2024 minLSTM recurrence: h' = f' h + i' g(Wx), with f' + i' = 1.
-- The feature pair passes through unchanged; there is no L2 normalization,
-- output gate, or post-recurrence LayerNorm/BatchRenorm.
stepCellFwd :
  Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
  AffPair CellAct Int
stepCellFwd q1 sA sB k0 k1 wi wig wfg c x0 x1 =
  split2 x0 (\ x0a x0b ->
  split2 x1 (\ x1a x1b ->
  withPair (whbfPairAff x0a x1a x0b x1b) (\ wx0 wx1 ->
  split2 wx0 (\ x0ForF0 x0ForGrad ->
  split2 wx1 (\ x1ForF1 x1ForGrad ->
  split2 sA (\ sA1 sA2 ->
  split2 k0 (\ k0a k0b ->
  split2 k1 (\ k1a k1b ->
    let f0 = qmulAff sA1 k1a (qmulAff sA2 k0a x0ForF0)
        f1 = qmulAff sB k1b (qmulAff 26 k0b x1ForF1)
    in split4 f0 (\ f0Candidate f0InputGate f0ForgetGate f0ForCache ->
       let candidateInput = hsShiftR (f0Candidate - f1) 1
       in split2 candidateInput (\ ci0 ciCache ->
          let candidatePre = qmulAff 26 wi ci0
          in split2 candidatePre (\ cp0 cpCache ->
             split2 q1 (\ qSigInput qSigForget ->
               let candidate = minLstmCandidateAff q1 cp0
                   inputPre = qmulAff 26 wig f0InputGate
                   forgetPre = qmulAff 26 wfg f0ForgetGate
               in split2 inputPre (\ ig0 igCache ->
                  split2 forgetPre (\ fg0 fgCache ->
                    let inputRaw = qm4Same qSigInput ig0
                        forgetRaw = qm4Same qSigForget fg0
                        gateSum = inputRaw + forgetRaw
                        gateDenom = hsMaxInt gateSum 1
                    in split2 gateDenom (\ denomForDivide denomForCache ->
                       let forgetNorm = libdivideS64ScaledAff forgetRaw 26 denomForDivide
                       in split2 forgetNorm (\ forgetForStep forgetForCache ->
                          let inputNorm = 67108864 - forgetForStep
                          in split2 inputNorm (\ inputForStep inputForCache ->
                             split2 c (\ previousForStep previousForCache ->
                               split2 candidate (\ candidateForStep candidateForCache ->
                                 let next = minLstmApplyMonoidAff 26 forgetForStep
                                              (qmulAff 26 inputForStep candidateForStep)
                                              previousForStep
                                 in MkAffPair
                                      (MkCellAct x0ForGrad x1ForGrad f0ForCache ciCache cpCache
                                        candidateForCache igCache fgCache denomForCache
                                        forgetForCache inputForCache previousForCache)
                                      next))))))))))))))))

{-# COMPILE AGDA2HS stepCellFwd #-}

-- Step-local pullback is an instance of the iterative cotangent evaluator.
-- Previous-state cotangent is exposed for the sequence-level CHAD evaluator.
pullMinLstmCellAff :
  Int -> Int -> Int -> Int -> Int -> Int -> Int ->
  CellAct ->
  AffPair Int (AffPair (Int × Int) (AffPair Int (Int × Int)))
pullMinLstmCellAff q1 dState k0 k1 wi wig wfg act =
  withCellAct act
    (\ x0 x1 f0 candidateInput candidatePre candidate inputPre forgetPre
       gateDenom forgetNorm inputNorm previous ->
    split3 q1 (\ qCandidate qInput qForget ->
    withAffPair
      (minLstmStepCotangents 26 forgetNorm previous inputNorm candidate dState)
      (\ gateCotangents candidateCotangent ->
       withPair gateCotangents (\ dForget rest0 ->
       withPair rest0 (\ dPrevious dInput ->
       let dCandidatePre = minLstmCandidatePullAff qCandidate 26 candidateCotangent candidatePre
           dInputRaw = libdivideS64ScaledAff
             (qmulAff 26 dInput forgetNorm - qmulAff 26 dForget inputNorm)
             26 gateDenom
           dForgetRaw = libdivideS64ScaledAff
             (qmulAff 26 dForget inputNorm - qmulAff 26 dInput forgetNorm)
             26 gateDenom
       in split2 candidateInput (\ ciForGrad _ ->
          split2 f0 (\ f0ForInputGrad f0ForForgetGrad ->
          split2 wig (\ wigForGrad wigForInput ->
          split2 wfg (\ wfgForGrad wfgForInput ->
          split2 wi (\ wiForGrad wiForInput ->
          let dInputPre = pullMinLstmGateAff qInput 26 dInputRaw inputPre
              dForgetPre = pullMinLstmGateAff qForget 26 dForgetRaw forgetPre
              gWi = qmulAff 26 dCandidatePre ciForGrad
              gWig = qmulAff 26 dInputPre f0ForInputGrad
              gWfg = qmulAff 26 dForgetPre f0ForForgetGrad
              dCandidateInput = qmulAff 26 dCandidatePre wiForInput
              dF0 = hsShiftR dCandidateInput 1
                    + qmulAff 26 dInputPre wigForInput
                    + qmulAff 26 dForgetPre wfgForInput
              dF1 = 0 - hsShiftR dCandidateInput 1
          in split2 dF0 (\ dF0a dF0b ->
             split2 dF1 (\ dF1a dF1b ->
             split2 x0 (\ x0a x0b ->
             split2 x1 (\ x1a x1b ->
             split2 k0 (\ k0a k0b ->
             split2 k1 (\ k1a k1b ->
               let gK0 = qmulAff 26 dF0a (qmulAff 26 k1a x0a)
                        + qmulAff 26 dF1a (qmulAff 26 k1b x1a)
                   gK1 = qmulAff 26 dF0b (qmulAff 26 k0a x0b)
                        + qmulAff 26 dF1b (qmulAff 26 k0b x1b)
               in MkAffPair dPrevious
                    (MkAffPair (gK0 , gK1) (MkAffPair gWi (gWig , gWfg)))))))))))))))

{-# COMPILE AGDA2HS eqIntAff #-}
{-# COMPILE AGDA2HS absAff #-}
{-# COMPILE AGDA2HS monusAff #-}
{-# COMPILE AGDA2HS reluAff #-}
{-# COMPILE AGDA2HS qmulAff #-}
{-# COMPILE AGDA2HS whbfPairAff #-}
{-# COMPILE AGDA2HS qm4Aff #-}
{-# COMPILE AGDA2HS qm4GeLUAff #-}
{-# COMPILE AGDA2HS qm4GeLUDerivSame #-}
{-# COMPILE AGDA2HS bitLenPos62Aff #-}
{-# COMPILE AGDA2HS libdivideS64ScaledAff #-}
{-# COMPILE AGDA2HS invSqrtStep30Aff #-}
{-# COMPILE AGDA2HS invSqrtClzNrAff #-}
{-# COMPILE AGDA2HS qm4Same #-}
{-# COMPILE AGDA2HS qtanhSame #-}
{-# COMPILE AGDA2HS qm4GeLUSame #-}
{-# COMPILE AGDA2HS qcosPiAff #-}
{-# COMPILE AGDA2HS coupledL2PairAff #-}
{-# COMPILE AGDA2HS qlogUnitAff #-}
{-# COMPILE AGDA2HS listMaxAff #-}
{-# COMPILE AGDA2HS quantmoid4UnnormPairsAff #-}
{-# COMPILE AGDA2HS quantmoid4SoftStepAff #-}
{-# COMPILE AGDA2HS quantmoid4SoftEvalAff #-}
{-# COMPILE AGDA2HS duelingAdvSumAff #-}
{-# COMPILE AGDA2HS duelingCenterAff #-}
{-# COMPILE AGDA2HS stepActionHeadsAff #-}

{-# COMPILE AGDA2HS minLstmMonoidComposeAff #-}
{-# COMPILE AGDA2HS minLstmApplyMonoidAff #-}
{-# COMPILE AGDA2HS pullMulAff #-}
{-# COMPILE AGDA2HS pullQm4Aff #-}
{-# COMPILE AGDA2HS pullTanh2Aff #-}
{-# COMPILE AGDA2HS pullCoupledL2PairAff #-}
{-# COMPILE AGDA2HS pullHuberPinAff #-}
{-# COMPILE AGDA2HS pullMinLstmCellAff #-}
{-# COMPILE AGDA2HS munchBonusAff #-}
{-# COMPILE AGDA2HS streamStepParamAff #-}
{-# COMPILE AGDA2HS stepCellFwd #-}

data Model : Set where
  MkModel :
    ParamState -> ParamState -> ParamState -> ParamState ->
    ParamState -> ParamState -> ParamState -> List ParamState ->
    Int -> Int ->
    Model

{-# COMPILE AGDA2HS Model #-}

initActionHeads : List Int -> List ParamState
initActionHeads []       = []
initActionHeads (w ∷ ws) = MkParam w 0 0 ∷ initActionHeads ws

{-# COMPILE AGDA2HS initActionHeads #-}

initModel : Hyper -> Int -> List Int -> Model
initModel _ s0 actWeights =
  split7 s0 (\ a b c d e f g ->
    MkModel
      (MkParam a 0 0) (MkParam b 0 0) (MkParam c 0 0) (MkParam d 0 0)
      (MkParam e 0 0) (MkParam f 0 0) (MkParam g 0 0) (initActionHeads actWeights)
      0 0)

stepModelRaw :
  Hyper -> Model ->
  Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
  Model
stepModelRaw
  h
  (MkModel k0P k1P wiP wigP wfgP wogP vwP aws c _)
  x0 x1 eIn eOut r3 tau qIdx actIdx =
  withHyper h (\ q1 sh _ _ horizon lrSh betaQ l2Keep epsQ lnEps ts5Pct gamma3 munchSh tempSh noisySh ->
  withParam k0P  (\ k0  ke0  kv0  ->
  withParam k1P  (\ k1  ke1  kv1  ->
  withParam wiP  (\ wi  wei  wiv  ->
  withParam wigP (\ wig weig wigv ->
  withParam wfgP (\ wfg wefg wfgv ->
  withParam wogP (\ wog weog wogv ->
  withParam vwP  (\ vw  ve   vwv  ->
  split6 sh (\ sA sB sC sF sG sMag ->
  split8 sMag (\ sm0 sm1 sm2 sm3 sm4 sm5 sm6 sm7 ->
  split7 q1 (\ q1a q1b q1c q1f q1g q1h q1t ->
  split2 q1t (\ q1t0 q1t1 ->
  split6 q1g (\ q1g1 q1i0 q1i1 q1f0 q1f1 q1o ->
  split2 q1o (\ q1o0 q1o1 ->
  split8 betaQ (\ b0 b1 b2 b3 b4 b5 b6 b7 ->
  split8 (q1h - l2Keep) (\ d0 d1 d2 d3 d4 d5 d6 d7 ->
  split8 epsQ (\ iv0 iv1 iv2 iv3 iv4 iv5 iv6 iv7 ->
  split3 (hsShiftR q1a lrSh) (\ lrA lrB lr2raw ->
  split6 (hsShiftR lr2raw 1) (\ lr2a lr2b lr2c lr2d lr2e lr2f ->
  split2 gamma3 (\ gm0 gm1 ->
  -- StreamingOptimizer trace decay: gamma * lambda, with lambda = 0.8.
  -- Q26(0.8) = 53687091; keep this entirely in integer fixed-point.
  let glVal = qmulAff 26 gm0 53687091
  in split8 glVal (\ gl0 gl1 gl2 gl3 gl4 gl5 gl6 gl7 ->
  split3 k0 (\ k0a k0b k0c ->
  split3 k1 (\ k1a k1b k1c ->
  split3 wi (\ wia wib wic ->
  split3 wig (\ wiga wigb wigc ->
  split3 wfg (\ wfga wfgb wfgc ->
  split3 wog (\ woga wogb wogc ->
  split2 iv0 (\ iv0a iv0b ->
  split2 lnEps (\ leA leB ->
  withCellAct (stepCellFwd q1b sA sB iv0a leA k0a k1a wia wiga wfga woga c x0 x1)
    (\ nx0b nx1b ci1 f0e f0f cp1 cp2 cc1 igP1 igP2 fgP1 fgP2 ogP1 ogP2 gs2 fgNorm igNb ogAb cb cn2 cn3 cn4 zg1 hnL2 d0c d1c ->
      split3 tau (\ tau0 tau1 tau2 ->
      let cosT = qcosPiAff q1f tau0 qIdx
      in split2 cosT (\ cosTa cosTb ->
         let cosM = 67108864 + reluAff cosTa cosTb
         in split2 cosM (\ cosM0 cosM1 ->
            split4 hnL2 (\ hl0 hl1 hl3 hl4 ->
            split4 (qmulAff 26 hl0 cosM0) (\ hIqn0 hIqn1 hIqn2 hIqn3 ->
            split3 vw (\ vwa vwb vwc ->
            let noisyTerm = hsShiftR (qmulAff 26 hl1 (qmulAff 26 eIn eOut)) noisySh
                vEst = qmulAff 26 vwa hIqn0 + noisyTerm
            in split3 actIdx (\ actA actB actC ->
               withDuelingRes (duelingAdvSumAff 0 actA hIqn1 aws) (\ totCnt totSum wSum awAct rawAdvList aws1 ->
               split3 totCnt (\ tc0 tc1 tc2 ->
               let aMean = libdivideS64ScaledAff totSum 26 (tc0 * 67108864)
                   qsAll = duelingCenterAff vEst aMean rawAdvList
               in split2 munchSh (\ ms0 ms1 ->
                  withAffPair (quantmoid4SoftEvalAff actB q1c tempSh leB ms0 qsAll) (\ qAct lpVSoft ->
                  withAffPair lpVSoft (\ lpAct vSoft ->
                  let munchBonus = munchBonusAff lpAct ms1
                      rMunch = r3 + munchBonus
                      td     = rMunch + qmulAff 26 gm1 vSoft - qAct
                      dk     = pullHuberPinAff sC ts5Pct td tau1 (67108864 - tau2)
                  in split8 dk (\ dkA dkB dkC dkD dkE dkF dkG dkH ->
                     let aWMean = libdivideS64ScaledAff wSum 26 (tc1 * 67108864)
                         dHiqn  = qmulAff 26 (vwb + awAct - aWMean) cosM1
                         cellRe = MkCellAct nx0b nx1b ci1 f0e f0f cp1 cp2 cc1 igP1 igP2 fgP1 fgP2 ogP1 ogP2 gs2 fgNorm igNb ogAb cb cn2 cn3 cn4 zg1 hl4 d0c d1c
                     in withAffPair
                          (pullMinLstmCellAff q1g1 (q1o0 + q1o1) (q1t0 + q1t1) (q1i0 + q1i1) (q1f0 + q1f1) sF
                             dHiqn k0b k1b wib wigb wfgb wogb cellRe)
                          (\ stOut gTuple ->
                             withAffPair stOut (\ cnOut hnDrop ->
                             withAffPair gTuple (\ gLeft gRight ->
                             withAffPair gLeft (\ gK0 gK1Wi ->
                             withAffPair gK1Wi (\ gK1 gWi ->
                             withAffPair gRight (\ gWig gWfgWog ->
                             withAffPair gWfgWog (\ gWfg gWog ->
                             let gVw  = hIqn2
                                 gAw  = hIqn3
                                 k0N  = streamStepParamAff sm0 26 26 26 gl0 b0 d0 lr2a iv0b (MkParam k0c ke0 kv0) gK0 dkA optCert
                                 k1N  = streamStepParamAff sm1 26 26 26 gl1 b1 d1 lr2b iv1  (MkParam k1c ke1 kv1) gK1 dkB optCert
                                 wiN  = streamStepParamAff sm2 26 26 26 gl2 b2 d2 lr2c iv2  (MkParam wic wei wiv) gWi dkC optCert
                                 wigN = streamStepParamAff sm3 26 26 26 gl3 b3 d3 lr2d iv3  (MkParam wigc weig wigv) gWig dkD optCert
                                 wfgN = streamStepParamAff sm4 26 26 26 gl4 b4 d4 lr2e iv4  (MkParam wfgc wefg wfgv) gWfg dkE optCert
                                 wogN = streamStepParamAff sm5 26 26 26 gl5 b5 d5 lr2f iv5  (MkParam wogc weog wogv) gWog dkF optCert
                                 vwN  = streamStepParamAff sm6 26 26 26 gl6 b6 d6 lrA  iv6  (MkParam vwc ve vwv) gVw dkG optCert
                                 awsN = stepActionHeadsAff 0 actC tc2 sm7 gl7 b7 d7 lrB iv7 gAw dkH aws1
                             in hsSeq hnDrop
                                  (MkModel k0N k1N wiN wigN wfgN wogN vwN awsN cnOut hl3)))))))))))))))))))))))))))))))))))))))))))))))))))

{-# COMPILE AGDA2HS initModel #-}
{-# COMPILE AGDA2HS stepModelRaw #-}

-- One compile-time manifest owns runtime closure, affine boundaries,
-- trusted leaves, rewrite rules, and shared metatheory dependencies.
record BendManifest : Set where
  no-eta-equality
  constructor mkBendManifest
  field
    runtimeRoots : List Name
    runtimeWhitelist : List Name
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

stepModelConnected :
  (@0 semantics : CanonicalLearnerSemantics) ->
  Hyper ->
  Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
  Model -> Model
stepModelConnected _ h x0 x1 eIn eOut r3 tau qIdx actIdx m =
  stepModelRaw h m x0 x1 eIn eOut r3 tau qIdx actIdx

centeredWordQ26 : Int -> Int
centeredWordQ26 word = hsShiftR (word - 2147483648) 5

centerPhilox4Q26 : Int × (Int × (Int × Int)) -> Int × (Int × (Int × Int))
centerPhilox4Q26 (r0 , (r1 , (r2 , r3))) =
  ( centeredWordQ26 r0
  , (centeredWordQ26 r1 , (centeredWordQ26 r2 , centeredWordQ26 r3))
  )

philox4Q26 :
  Int -> Int -> Int -> Int -> Int -> Int ->
  Int × (Int × (Int × Int))
philox4Q26 key0 key1 counter0 counter1 counter2 counter3 =
  centerPhilox4Q26 (philox4x32Ten key0 key1 counter0 counter1 counter2 counter3)

stepModelConnectedCRN :
  (@0 semantics : CanonicalLearnerSemantics) ->
  Hyper ->
  Int -> Int -> Int -> Int -> Int -> Int -> Bool ->
  Int -> Int -> Int -> Int -> Int -> Int ->
  Model -> Model
stepModelConnectedCRN _ h key0 key1 episode stepIndex noiseSite blockIndex anti
  x0 x1 r3 tau qIdx actIdx m =
  withPair (philox4Q26 key0 key1 episode stepIndex noiseSite blockIndex)
    (\ eIn noiseRest ->
      withPair noiseRest (\ eOut _ ->
        let pairedNoise = hsSelectInt anti (0 - eOut) eOut
        in stepModelRaw h m x0 x1 eIn pairedNoise r3 tau qIdx actIdx))

{-# COMPILE AGDA2HS centeredWordQ26 #-}
{-# COMPILE AGDA2HS centerPhilox4Q26 #-}
{-# COMPILE AGDA2HS philox4Q26 #-}
{-# COMPILE AGDA2HS stepModelConnectedCRN #-}

learnerBendManifest : BendManifest
learnerBendManifest = record
  { runtimeRoots =
      quote stepModelConnected
      ∷ quote stepModelConnectedCRN
      ∷ quote initModel
      ∷ quote philox4Q26
      ∷ quote splitNat2
      ∷ quote splitBool2
      ∷ quote iterativeCotangents
      ∷ quote minLstmStepCotangents
      ∷ quote minLstmSequenceCotangents
      ∷ []
  ; runtimeWhitelist =
      quote stepModelConnected
      ∷ quote stepModelConnectedCRN
      ∷ quote philox4Q26
      ∷ quote centerPhilox4Q26
      ∷ quote centeredWordQ26
      ∷ quote philox4x32Ten
      ∷ quote dupInt
      ∷ quote dupNat
      ∷ quote dupBool
      ∷ quote hsShiftR
      ∷ quote hsShiftL
      ∷ quote hsCountLeadingZeros
      ∷ quote hsBangApp
      ∷ quote hsSeq
      ∷ quote Number.fromNat
      ∷ quote Haskell.Prelude.Num._+_
      ∷ quote Haskell.Prelude.Num._-_
      ∷ quote Haskell.Prelude.Num._*_
      ∷ quote Haskell.Prelude.Eq._==_
      ∷ quote Haskell.Prelude.Ord._<_
      ∷ quote Haskell.Prelude.Ord._<=_
      ∷ quote Int
      ∷ quote Bool
      ∷ quote Nat
      ∷ quote IsTrue
      ∷ quote IsFalse
      ∷ quote ⊤
      ∷ quote List
      ∷ quote _×_
      ∷ quote AffPair
      ∷ quote Agda.Primitive.Level
      ∷ quote True
      ∷ quote False
      ∷ quote zero
      ∷ quote suc
      ∷ quote IsTrue.itsTrue
      ∷ quote IsFalse.itsFalse
      ∷ quote tt
      ∷ quote []
      ∷ quote _∷_
      ∷ quote _,_
      ∷ quote MkAffPair
      ∷ quote MkHyper
      ∷ quote MkParam
      ∷ quote MkDuelingRes
      ∷ quote MkCellAct
      ∷ quote MkModel
      ∷ quote Haskell.Prelude.iNumInt
      ∷ quote Haskell.Prelude.iNumberInt
      ∷ quote Haskell.Prelude.iEqInt
      ∷ quote Haskell.Prelude.iOrdInt
      ∷ quote Agda.Primitive.lzero
      ∷ quote Agda.Primitive.lsuc
      ∷ quote Agda.Primitive._⊔_
      ∷ quote Hyper
      ∷ quote ParamState
      ∷ quote Model
      ∷ quote withPair
      ∷ quote split2
      ∷ quote withNatPair
      ∷ quote splitNat2
      ∷ quote withBoolPair
      ∷ quote splitBool2
      ∷ quote withParam
      ∷ quote withHyper
      ∷ quote withDuelingRes
      ∷ quote withAffPair
      ∷ quote withCellAct
      ∷ quote DuelingRes
      ∷ quote CellAct
      ∷ quote hsSelectInt
      ∷ quote hsAbsInt
      ∷ quote hsMaxInt
      ∷ quote split3
      ∷ quote split4
      ∷ quote split5
      ∷ quote split6
      ∷ quote split7
      ∷ quote split8
      ∷ quote eqIntAff
      ∷ quote absAff
      ∷ quote monusAff
      ∷ quote reluAff
      ∷ quote qmulAff
      ∷ quote whbfPairAff
      ∷ quote qm4Aff
      ∷ quote qm4GeLUAff
      ∷ quote qm4GeLUDerivSame
      ∷ quote bitLenPos62Aff
      ∷ quote libdivideS64BranchfreeGen
      ∷ quote libdivideS64BranchfreeDo
      ∷ quote libdivideS64ScaledAff
      ∷ quote invSqrtStep30Aff
      ∷ quote invSqrtClzNrAff
      ∷ quote qm4Same
      ∷ quote qtanhSame
      ∷ quote qm4GeLUSame
      ∷ quote qcosPiAff
      ∷ quote coupledL2PairAff
      ∷ quote qlogUnitAff
      ∷ quote listMaxAff
      ∷ quote quantmoid4UnnormPairsAff
      ∷ quote quantmoid4SoftStepAff
      ∷ quote quantmoid4SoftEvalAff
      ∷ quote duelingAdvSumAff
      ∷ quote duelingCenterAff
      ∷ quote stepActionHeadsAff

      ∷ quote minLstmMonoidComposeAff
      ∷ quote minLstmApplyMonoidAff
      ∷ quote pullMulAff
      ∷ quote pullQm4Aff
      ∷ quote pullTanh2Aff
      ∷ quote pullCoupledL2PairAff
      ∷ quote pullHuberPinAff
      ∷ quote pullMinLstmCellAff
      ∷ quote munchBonusAff
      ∷ quote streamStepParamAff
      ∷ quote stepCellFwd
      ∷ quote CotIndex
      ∷ quote CotIndexZero
      ∷ quote CotIndexSuc
      ∷ quote CotExpr
      ∷ quote CotVar
      ∷ quote CotAdd
      ∷ quote CotMul
      ∷ quote CotQmul
      ∷ quote CotTape
      ∷ quote TapeVar
      ∷ quote TapeAdd
      ∷ quote TapeMul
      ∷ quote TapeQmul
      ∷ quote CotFuel
      ∷ quote CotFuelZero
      ∷ quote CotFuelSuc
      ∷ quote cotFuelAdd
      ∷ quote CotTapeResult
      ∷ quote MkCotTapeResult
      ∷ quote withCotTapeResult
      ∷ quote cotTape
      ∷ quote cotZeros
      ∷ quote cotangentAccumulate
      ∷ quote cotangentWorklist
      ∷ quote iterativeCotangents
      ∷ quote cotangentFour
      ∷ quote withCotangentFour
      ∷ quote minLstmStepCotangents
      ∷ quote MinLstmStep
      ∷ quote MkMinLstmStep
      ∷ quote cotIndexForget
      ∷ quote cotIndexInput
      ∷ quote cotIndexCandidate
      ∷ quote cotStepCount
      ∷ quote cotSequenceShape
      ∷ quote minLstmSequenceExpr
      ∷ quote minLstmSequenceCotangents
      ∷ quote appendMinLstmSteps
      ∷ quote applyMinLstmStep
      ∷ quote applyMinLstmSteps
      ∷ quote cotangentPair
      ∷ quote pullMulArg0Aff
      ∷ quote initActionHeads
      ∷ quote initModel
      ∷ quote stepModelRaw
      ∷ quote champHyper
      ∷ []
  ; chadRoots =
      quote minLstmStepCotangents
      ∷ quote minLstmSequenceCotangents
      ∷ []
  ; chadWhitelist =
      quote minLstmStepCotangents
      ∷ quote minLstmSequenceCotangents
      ∷ quote minLstmSequenceExpr
      ∷ quote cotIndexForget
      ∷ quote cotIndexInput
      ∷ quote cotIndexCandidate
      ∷ quote cotStepCount
      ∷ quote cotSequenceShape
      ∷ quote iterativeCotangents
      ∷ quote cotTape
      ∷ quote cotFuelAdd
      ∷ quote withCotTapeResult
      ∷ quote cotZeros
      ∷ quote cotangentAccumulate
      ∷ quote cotangentWorklist
      ∷ quote cotangentFour
      ∷ quote withCotangentFour
      ∷ quote CotIndex
      ∷ quote CotExpr
      ∷ quote CotTape
      ∷ quote CotFuel
      ∷ quote CotTapeResult
      ∷ quote MinLstmStep
      ∷ quote CotIndexZero
      ∷ quote CotIndexSuc
      ∷ quote CotVar
      ∷ quote CotAdd
      ∷ quote CotMul
      ∷ quote CotQmul
      ∷ quote TapeVar
      ∷ quote TapeAdd
      ∷ quote TapeMul
      ∷ quote TapeQmul
      ∷ quote CotFuelZero
      ∷ quote CotFuelSuc
      ∷ quote MkCotTapeResult
      ∷ quote MkMinLstmStep
      ∷ quote qmulAff
      ∷ quote split2
      ∷ quote withPair
      ∷ quote dupInt
      ∷ quote hsShiftR
      ∷ quote Haskell.Prelude.Num._+_
      ∷ quote Haskell.Prelude.Num._-_
      ∷ quote Haskell.Prelude.Num._*_
      ∷ quote Int
      ∷ quote Nat
      ∷ quote List
      ∷ quote _×_
      ∷ quote AffPair
      ∷ quote MkAffPair
      ∷ quote zero
      ∷ quote suc
      ∷ quote []
      ∷ quote _∷_
      ∷ quote Haskell.Prelude.iNumInt
      ∷ []
  ; trustedAxioms =
      quote hsShiftR
      ∷ quote hsShiftL
      ∷ quote hsCountLeadingZeros
      ∷ quote hsBangApp
      ∷ quote hsSeq
      ∷ quote hsSelectInt
      ∷ quote hsAbsInt
      ∷ quote hsMaxInt
      ∷ quote libdivideS64BranchfreeGen
      ∷ quote libdivideS64BranchfreeDo
      ∷ quote philox4x32Ten
      ∷ []
  ; trustedPrimitives =
      quote Number.fromNat
      ∷ quote Haskell.Prelude.Num._+_
      ∷ quote Haskell.Prelude.Num._-_
      ∷ quote Haskell.Prelude.Num._*_
      ∷ quote Haskell.Prelude.Eq._==_
      ∷ quote Haskell.Prelude.Ord._<_
      ∷ quote Haskell.Prelude.Ord._<=_
      ∷ []
  ; trustedTypes =
      quote Int
      ∷ quote Bool
      ∷ quote Nat
      ∷ quote List
      ∷ quote _×_
      ∷ quote Agda.Primitive.Level
      ∷ []

  ; runtimeDataTypes =
      quote Int
      ∷ quote Bool
      ∷ quote Nat
      ∷ quote List
      ∷ quote _×_
      ∷ quote Agda.Primitive.Level
      ∷ quote IsTrue
      ∷ quote IsFalse
      ∷ quote ⊤
      ∷ quote AffPair
      ∷ quote Hyper
      ∷ quote ParamState
      ∷ quote DuelingRes
      ∷ quote CellAct
      ∷ quote Model
      ∷ quote CotIndex
      ∷ quote CotExpr
      ∷ quote CotTape
      ∷ quote CotFuel
      ∷ quote CotTapeResult
      ∷ quote MinLstmStep
      ∷ []

  ; dataConstructors =
      quote True
      ∷ quote False
      ∷ quote zero
      ∷ quote suc
      ∷ quote IsTrue.itsTrue
      ∷ quote IsFalse.itsFalse
      ∷ quote tt
      ∷ quote []
      ∷ quote _∷_
      ∷ quote _,_
      ∷ quote MkAffPair
      ∷ quote MkHyper
      ∷ quote MkParam
      ∷ quote MkDuelingRes
      ∷ quote MkCellAct
      ∷ quote MkModel
      ∷ quote CotIndexZero
      ∷ quote CotIndexSuc
      ∷ quote CotVar
      ∷ quote CotAdd
      ∷ quote CotMul
      ∷ quote CotQmul
      ∷ quote TapeVar
      ∷ quote TapeAdd
      ∷ quote TapeMul
      ∷ quote TapeQmul
      ∷ quote CotFuelZero
      ∷ quote CotFuelSuc
      ∷ quote MkCotTapeResult
      ∷ quote MkMinLstmStep
      ∷ []
  ; trustedInstances =
      quote Haskell.Prelude.iNumberNat
      ∷ quote Haskell.Prelude.iNumNat
      ∷ quote Haskell.Prelude.iEqNat
      ∷ quote Haskell.Prelude.iOrdNat
      ∷ quote Haskell.Prelude.iNumInt
      ∷ quote Haskell.Prelude.iNumberInt
      ∷ quote Haskell.Prelude.iEqInt
      ∷ quote Haskell.Prelude.iOrdInt
      ∷ []
  ; trustedUniverses =
      quote Agda.Primitive.lzero
      ∷ quote Agda.Primitive.lsuc
      ∷ quote Agda.Primitive._⊔_
      ∷ []
  ; erasedConstraints =
      quote IsTrue
      ∷ quote IsFalse
      ∷ []
  ; rewriteRules =
      quote qStepZero
      ∷ quote qStepSmnRule
      ∷ quote libdivideS64ScaledAffRule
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
      ∷ []
  ; copyPolicy =
      (quote split2 , quote dupInt)
      ∷ (quote splitNat2 , quote dupNat)
      ∷ (quote splitBool2 , quote dupBool)
      ∷ []
  ; copyEliminators =
      quote withPair
      ∷ quote withNatPair
      ∷ quote withBoolPair
      ∷ []
  }

-- ============================================================================
-- PART IV. PURE WHITELIST STRICT-AFFINE + BEND2 + REWRITE + SMN/DDC + CHAD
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

  natEq : Nat -> Nat -> Bool
  natEq zero    zero    = True
  natEq zero    (suc _) = False
  natEq (suc _) zero    = False
  natEq (suc a) (suc b) = natEq a b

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
  natMem x (y ∷ ys) = natEq x y || natMem x ys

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
  allZeroCounts (c ∷ cs) = natEq c zero && allZeroCounts cs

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
  ...   | True  = (□ ∷ occs , (okRest && natEq c zero , remCs))
  ...   | False = ((if natEq c (suc zero) then ■ else □) ∷ occs , (okRest && natLe c (suc zero) , remCs))

  isPrimitiveCopyBoundary : Name -> Bool
  isPrimitiveCopyBoundary fn = copyBoundaryMember fn (copyPolicy learnerBendManifest)

  isRawDup : Name -> Bool
  isRawDup nm = rawCopyMember nm (copyPolicy learnerBendManifest)

  trustedAxiom : Name -> Bool
  trustedAxiom nm = nameMember nm (trustedAxioms learnerBendManifest)

  trustedPrimitive : Name -> Bool
  trustedPrimitive nm = nameMember nm (trustedPrimitives learnerBendManifest)

  trustedType : Name -> Bool
  trustedType nm = nameMember nm (trustedTypes learnerBendManifest)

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
  isAllowedRuntimeData nm = nameMember nm (runtimeDataTypes learnerBendManifest)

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
      (isPrimitiveCopyBoundary owner && isRawDup fn)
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
      if allowDup && nameMember f (copyEliminators learnerBendManifest)
        then (let (ec , ok) = auditCopyPairSpine wl erasedIdxs es
              in (ec , ok && nameMember f wl))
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
    auditCopyArgument wl erasedIdxs (def f (a ∷ es)) =
      let (ec , ok) = auditElimsVec wl erasedIdxs False (a ∷ es)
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

  countName : Name -> List Name -> Nat
  countName _ [] = zero
  countName target (fn ∷ fns) =
    natAdd (if primQNameEquality target fn then suc zero else zero) (countName target fns)

  allCopyRefsZero : List (Name × Name) -> List Name -> Bool
  allCopyRefsZero [] _ = True
  allCopyRefsZero ((boundary , raw) ∷ policies) refs =
    natEq (countName raw refs) zero && allCopyRefsZero policies refs

  allOtherCopyRefsZero : Name -> List (Name × Name) -> List Name -> Bool
  allOtherCopyRefsZero _ [] _ = True
  allOtherCopyRefsZero expected ((boundary , raw) ∷ policies) refs =
    (primQNameEquality expected raw || natEq (countName raw refs) zero) &&
    allOtherCopyRefsZero expected policies refs

  checkDupPolicy : Name -> List Name -> Bool
  checkDupPolicy owner refs = checkCopyPolicy owner refs (copyPolicy learnerBendManifest)
    where
      checkCopyPolicy : Name -> List Name -> List (Name × Name) -> Bool
      checkCopyPolicy owner refs [] = allCopyRefsZero (copyPolicy learnerBendManifest) refs
      checkCopyPolicy owner refs ((boundary , raw) ∷ policies)
        with primQNameEquality owner boundary
      ... | True =
        natEq (countName raw refs) (suc zero) &&
        allOtherCopyRefsZero raw (copyPolicy learnerBendManifest) refs
      ... | False =
        natEq (countName raw refs) zero &&
        checkCopyPolicy owner refs policies

  -- Regression checks for the three closed, type-specific affine
  -- duplication boundaries.  A mismatched or repeated raw copy is rejected.
  @0 intCopyBoundaryAccepted :
    checkDupPolicy (quote split2) (quote dupInt ∷ []) ≡ True
  intCopyBoundaryAccepted = refl

  @0 natCopyBoundaryAccepted :
    checkDupPolicy (quote splitNat2) (quote dupNat ∷ []) ≡ True
  natCopyBoundaryAccepted = refl

  @0 boolCopyBoundaryAccepted :
    checkDupPolicy (quote splitBool2) (quote dupBool ∷ []) ≡ True
  boolCopyBoundaryAccepted = refl

  @0 mismatchedNatCopyRejected :
    checkDupPolicy (quote split2) (quote dupNat ∷ []) ≡ False
  mismatchedNatCopyRejected = refl

  @0 repeatedIntCopyRejected :
    checkDupPolicy (quote split2) (quote dupInt ∷ quote dupInt ∷ []) ≡ False
  repeatedIntCopyRejected = refl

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
  @0 sharedDependencyIsAcyclic :
    checkNoMutualSelf (quote split4) [] (quote split2 ∷ []) ≡ True
  sharedDependencyIsAcyclic = refl

  @0 ancestorBackEdgeIsCyclic :
    checkNoMutualSelf (quote split4) (quote split2 ∷ []) (quote split2 ∷ []) ≡ False
  ancestorBackEdgeIsCyclic = refl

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
                dupOK = checkDupPolicy fn refs
                polOK = auditPolType ty
                acycOK = checkNoMutualSelf fn stackSeen refs
                chadOK = nameMember fn wl
            in if not chadOK then
                 typeError (strErr "Iterative-CHAD global whitelist violation: " ∷ strErr (primShowQName fn) ∷ [])
               else if not dupOK then
                 typeError (strErr "Affine copy policy violation in " ∷ strErr (primShowQName fn) ∷ [])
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

{-# COMPILE AGDA2HS stepModelConnected #-}
