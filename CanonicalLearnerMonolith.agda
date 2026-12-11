{-# OPTIONS
--rewriting
--confluence-check
--no-eta-equality
--no-projection-like
--no-fast-reduce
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
open import Haskell.Prelude public
open import Agda.Builtin.Word using (Word64; primWord64FromNat; primWord64ToNat)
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

module ReflectionAPI where
  open import Agda.Builtin.Reflection public

-- ============================================================================
-- SECTION I. METATHEORY + METAPROGRAMMING (FOUNDATIONS)
-- TypeTopology's erased continuity interface is a metatheory component.
--
-- Target: TypeTopology.DecidabilityOfNonContinuity
-- Pinned upstream source:
-- https://martinescardo.github.io/TypeTopology/TypeTopology.DecidabilityOfNonContinuity.html
--
-- The theorem is (f : ℕ∞ → ℕ) → ¬ continuous f + ¬¬ continuous f.
-- The erased declaration below records the external theorem interface. It is
-- not claimed as a local proof of the full TypeTopology development.
-- ============================================================================

data DNCFalsehood : Set where

DNCNot : Set -> Set
DNCNot P = P -> DNCFalsehood

natLeBool : Nat -> Nat -> Bool
natLeBool zero _ = True
natLeBool (suc _) zero = False
natLeBool (suc m) (suc n) = natLeBool m n

{-# COMPILE AGDA2HS natLeBool #-}

finiteNatMonotone :
  (bound index : Nat) ->
  natLeBool (suc index) bound ≡ True ->
  natLeBool index bound ≡ True
finiteNatMonotone bound zero _ = refl
finiteNatMonotone zero (suc index) ()
finiteNatMonotone (suc bound) (suc index) p =
  finiteNatMonotone bound index p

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

finiteCantorNat : Nat -> CantorNatInfinity
finiteCantorNat n =
  MkCantorNatInfinity
    (λ k -> natLeBool k n)
    (finiteNatMonotone n)

CantorContinuousAtInfinity :
  (CantorNatInfinity -> Nat) -> Set
CantorContinuousAtInfinity f =
  Σ Nat (λ bound ->
    (n : Nat) ->
    natLeBool bound n ≡ True ->
    f (finiteCantorNat n) ≡ f coNatInfinite)

data DecidableNonContinuity (f : CantorNatInfinity -> Nat) : Set where
  discontinuous :
    DNCNot (CantorContinuousAtInfinity f) ->
    DecidableNonContinuity f
  notNotContinuous :
    DNCNot (DNCNot (CantorContinuousAtInfinity f)) ->
    DecidableNonContinuity f

postulate
  -- Erased statement copied from TypeTopology's constructive theorem.
  @0 typeTopologyDecidabilityOfNonContinuity :
    (f : CantorNatInfinity -> Nat) ->
    DecidableNonContinuity f

@0 dncInterfaceSmoke :
  (f : CantorNatInfinity -> Nat) ->
  DecidableNonContinuity f
dncInterfaceSmoke = typeTopologyDecidabilityOfNonContinuity

{-# FOREIGN AGDA2HS
import qualified Data.Bits as Bits
import qualified Data.Int as Ints
import qualified Data.Word as Words
import qualified Prelude as RawPrelude
#-}

-- ============================================================================
-- SHARED AGDA2HS HOST PRELUDE (narrow primitive boundary; not a domain section)
-- ============================================================================

postulate
  hsShiftR  : Int -> Int -> Int
  hsShiftL  : Int -> Int -> Int
  hsCountLeadingZeros : Int -> Int
  hsBangApp : ∀ {a b : Set} -> (a -> b) -> a -> b
  hsSeq     : ∀ {a b : Set} -> a -> b -> b
  dupInt    : Int -> (Int × Int)
  dupBool   : Bool -> (Bool × Bool)
  hsSelectInt : Bool -> Int -> Int -> Int
  hsAbsInt : Int -> Int
  hsMaxInt : Int -> Int -> Int
  libdivideS64BranchfreeGen : Int -> Int × Int
  libdivideS64BranchfreeDo : Int -> Int × Int -> Int

  @0 dupIntSpec : ∀ x -> dupInt x ≡ (x , x)
  @0 dupBoolSpec : ∀ b -> dupBool b ≡ (b , b)

dupNat : Nat -> (Nat × Nat)
dupNat n = (n , n)

@0 dupNatSpec : ∀ n -> dupNat n ≡ (n , n)
dupNatSpec n = refl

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

-- Philox is defined in the pure Agda section below; this host boundary contains only shared primitives.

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


-- Affine copy combinators and their equations belong to Section I.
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


-- ============================================================================
-- SECTION II. PHILOX4X32-10
--
-- Pure Agda specification of Random123 Philox4x32-10. Arithmetic is performed
-- in Nat, with every word explicitly truncated to 32 bits. This gives Agda a
-- reducible specification and keeps the Haskell extraction on the same code.
-- The 128-bit counter is addressed directly; RandomGen.split is not involved.
-- ============================================================================

word32Half : Nat -> Nat
word32Half zero = zero
word32Half (suc zero) = zero
word32Half (suc (suc n)) = suc (word32Half n)

word32Odd : Nat -> Bool
word32Odd zero = False
word32Odd (suc zero) = True
word32Odd (suc (suc n)) = word32Odd n

word32Bits : Nat -> Nat -> Nat -> Nat
word32Bits zero _ _ = zero
word32Bits (suc fuel) value place =
  splitNat2 value (\ valueBit valueShift ->
    splitNat2 place (\ placeBit placeDouble ->
      splitNat2 placeDouble (\ placeDoubleLeft placeDoubleRight ->
        (if word32Odd valueBit then placeBit else zero) +
        word32Bits fuel (word32Half valueShift)
          (placeDoubleLeft + placeDoubleRight))))

word32 : Nat -> Nat
word32 value = word32Bits 32 value 1

word32Drop : Nat -> Nat -> Nat
word32Drop zero value = value
word32Drop (suc fuel) value = word32Drop fuel (word32Half value)

xorBit32 : Bool -> Bool -> Bool
xorBit32 False False = False
xorBit32 False True = True
xorBit32 True False = True
xorBit32 True True = False

xorBits32 : Nat -> Nat -> Nat -> Nat -> Nat
xorBits32 zero _ _ _ = zero
xorBits32 (suc fuel) left right place =
  splitNat2 left (\ leftBit leftShift ->
    splitNat2 right (\ rightBit rightShift ->
      splitNat2 place (\ placeBit placeDouble ->
        splitNat2 placeDouble (\ placeDoubleLeft placeDoubleRight ->
          (if xorBit32 (word32Odd leftBit) (word32Odd rightBit)
            then placeBit else zero) +
          xorBits32 fuel (word32Half leftShift) (word32Half rightShift)
            (placeDoubleLeft + placeDoubleRight)))))

xorWord32 : Nat -> Nat -> Nat
xorWord32 left right =
  word32 (xorBits32 32 (word32 left) (word32 right) 1)

philoxMulHiLo32 : Nat -> Nat -> Nat × Nat
philoxMulHiLo32 left right =
  let product = word32 left * word32 right
  in splitNat2 product (\ highProduct lowProduct ->
       (word32 (word32Drop 32 highProduct), word32 lowProduct))

philoxRound32 :
  Nat -> Nat -> Nat ->
  Nat × (Nat × (Nat × Nat)) ->
  Nat × (Nat × (Nat × Nat))
philoxRound32 key0 key1 round (c0 , (c1 , (c2 , c3))) =
  splitNat2 round (\ round0 round1 ->
    let roundKey0 = word32 (key0 + 2654435769 * round0)
        roundKey1 = word32 (key1 + 3144134277 * round1)
    in withNatPair (philoxMulHiLo32 c0 3528531795) (\ hi0 lo0 ->
       withNatPair (philoxMulHiLo32 c2 3449720151) (\ hi1 lo1 ->
         (xorWord32 (xorWord32 hi1 c1) roundKey0 ,
           (lo1 ,
             (xorWord32 (xorWord32 hi0 c3) roundKey1 , lo0))))))

philoxRounds32 :
  Nat -> Nat -> Nat -> Nat ->
  Nat × (Nat × (Nat × Nat)) ->
  Nat × (Nat × (Nat × Nat))
philoxRounds32 zero _ _ _ counter = counter
philoxRounds32 (suc fuel) key0 key1 round counter =
  splitNat2 key0 (\ nextKey0 roundKey0 ->
    splitNat2 key1 (\ nextKey1 roundKey1 ->
      splitNat2 round (\ nextRound currentRound ->
        philoxRounds32 fuel nextKey0 nextKey1 (suc nextRound)
          (philoxRound32 roundKey0 roundKey1 currentRound counter))))

philox4x32Core :
  Nat -> Nat -> Nat -> Nat -> Nat -> Nat ->
  Nat × (Nat × (Nat × Nat))
philox4x32Core key0 key1 c0 c1 c2 c3 =
  philoxRounds32 10 (word32 key0) (word32 key1) 0
    (word32 c0 , (word32 c1 , (word32 c2 , word32 c3)))

intToWord32 : Int -> Nat
intToWord32 value = word32 (unsafeIntToNat value)

philoxWord32ToInt : Nat -> Int
philoxWord32ToInt value = int64 (primWord64FromNat (word32 value))

philoxWordsToInt :
  Nat × (Nat × (Nat × Nat)) ->
  Int × (Int × (Int × Int))
philoxWordsToInt (w0 , (w1 , (w2 , w3))) =
  (philoxWord32ToInt w0 ,
    (philoxWord32ToInt w1 ,
      (philoxWord32ToInt w2 , philoxWord32ToInt w3)))

philox4x32Ten :
  Int -> Int -> Int -> Int -> Int -> Int ->
  Int × (Int × (Int × Int))
philox4x32Ten key0 key1 c0 c1 c2 c3 =
  philoxWordsToInt
    (philox4x32Core
      (intToWord32 key0) (intToWord32 key1)
      (intToWord32 c0) (intToWord32 c1)
      (intToWord32 c2) (intToWord32 c3))

{-# COMPILE AGDA2HS word32Half #-}
{-# COMPILE AGDA2HS word32Odd #-}
{-# COMPILE AGDA2HS word32Bits #-}
{-# COMPILE AGDA2HS word32 #-}
{-# COMPILE AGDA2HS word32Drop #-}
{-# COMPILE AGDA2HS xorBit32 #-}
{-# COMPILE AGDA2HS xorBits32 #-}
{-# COMPILE AGDA2HS xorWord32 #-}
{-# COMPILE AGDA2HS philoxMulHiLo32 #-}
{-# COMPILE AGDA2HS philoxRound32 #-}
{-# COMPILE AGDA2HS philoxRounds32 #-}
{-# COMPILE AGDA2HS philox4x32Core #-}
{-# COMPILE AGDA2HS intToWord32 #-}
{-# COMPILE AGDA2HS philoxWord32ToInt #-}
{-# COMPILE AGDA2HS philoxWordsToInt #-}
{-# COMPILE AGDA2HS philox4x32Ten #-}

-- Agda-normalizing reference vectors from Random123 v1.07 / Hackage tests.
@0 philox4x32ZeroReference :
  philox4x32Core 0 0 0 0 0 0 ≡
    (1713891541 , (3781805453 , (3159862348 , 2600524760)))
philox4x32ZeroReference = refl

@0 philox4x32HackageReference :
  philox4x32Core 123 456 1542672372 2566503131 1333882027 3861633077 ≡
    (29730970 , (3363320613 , (1875631942 , 241052680)))
philox4x32HackageReference = refl

-- Center each Philox lane in Q26's half-open signed unit interval.
centeredWordQ26 : Int -> Int
centeredWordQ26 word = hsShiftR (word - 2147483648) 5

centerPhilox4Q26 :
  Int × (Int × (Int × Int)) -> Int × (Int × (Int × Int))
centerPhilox4Q26 (word0 , (word1 , (word2 , word3))) =
  (centeredWordQ26 word0 ,
    (centeredWordQ26 word1 ,
      (centeredWordQ26 word2 , centeredWordQ26 word3)))

philox4Q26 :
  Int -> Int -> Int -> Int -> Int -> Int ->
  Int × (Int × (Int × Int))
philox4Q26 key0 key1 episode stepIndex site block =
  centerPhilox4Q26
    (philox4x32Ten key0 key1 episode stepIndex site block)

philoxFirstQ26 : Int × (Int × (Int × Int)) -> Int
philoxFirstQ26 (first , _) = first

philoxSecondQ26 : Int × (Int × (Int × Int)) -> Int
philoxSecondQ26 (_ , (second , _)) = second

philoxSum4Q26 : Int × (Int × (Int × Int)) -> Int
philoxSum4Q26 (word0 , (word1 , (word2 , word3))) =
  word0 + word1 + word2 + word3

{-# COMPILE AGDA2HS centeredWordQ26 #-}
{-# COMPILE AGDA2HS centerPhilox4Q26 #-}
{-# COMPILE AGDA2HS philox4Q26 #-}
{-# COMPILE AGDA2HS philoxFirstQ26 #-}
{-# COMPILE AGDA2HS philoxSecondQ26 #-}
{-# COMPILE AGDA2HS philoxSum4Q26 #-}


-- ============================================================================
-- SECTION III. RNN LEARNER + ITERATIVE CHAD RUNTIME
-- ============================================================================

-- RNN runtime helpers and learner implementation continue below.
-- ============================================================================


qmulAff : Int -> Int -> Int -> Int
qmulAff sh a b = hsShiftR (a * b) sh

qdivAff : Int -> Int -> Int -> Int
qdivAff sh numerator denominator =
  libdivideS64BranchfreeDo
    (hsShiftL numerator sh)
    (libdivideS64BranchfreeGen (hsMaxInt denominator 1))

intDivAff : Int -> Int -> Int
intDivAff numerator denominator =
  libdivideS64BranchfreeDo numerator
    (libdivideS64BranchfreeGen (hsMaxInt denominator 1))

sqrtNewton : Nat -> Int -> Int -> Int
sqrtNewton zero _ estimate = estimate
sqrtNewton (suc fuel) radicand estimate =
  let quotient = intDivAff radicand estimate
      next = hsShiftR (estimate + quotient) 1
  in if quotient >= estimate then estimate
     else sqrtNewton fuel radicand (hsMaxInt 1 next)

integerSqrtAff : Int -> Int
integerSqrtAff radicand =
  if radicand <= 1 then hsMaxInt 0 radicand
  else sqrtNewton 64 radicand radicand

invSqrtQ26 : Int -> Int
invSqrtQ26 fanIn =
  integerSqrtAff
    (intDivAff (67108864 * 67108864) (hsMaxInt 1 fanIn))

absAff : Int -> Int
absAff = hsAbsInt

signAff : Int -> Int
signAff x = hsSelectInt (x < 0) (0 - 67108864)
  (hsSelectInt (0 < x) 67108864 0)

minIntAff : Int -> Int -> Int
minIntAff a b = hsSelectInt (a < b) a b

maxIntAff : Int -> Int -> Int
maxIntAff = hsMaxInt

appendList : List Int -> List Int -> List Int
appendList [] ys = ys
appendList (x ∷ xs) ys = x ∷ appendList xs ys

listLengthInt : ∀ {A : Set} -> List A -> Int
listLengthInt [] = 0
listLengthInt (_ ∷ xs) = 1 + listLengthInt xs

listZerosInt : Int -> List Int
listZerosInt n = if n <= 0 then [] else 0 ∷ listZerosInt (n - 1)

listSumInt : List Int -> Int
listSumInt [] = 0
listSumInt (x ∷ xs) = x + listSumInt xs

listAtInt : Int -> Int -> List Int -> Int
listAtInt n fallback [] = fallback
listAtInt n fallback (x ∷ xs) =
  if n <= 0 then x else listAtInt (n - 1) fallback xs

record Hyper : Set where
  no-eta-equality; pattern
  constructor MkHyper
  field
    qOne qShift gamma lambda tau munchausenAlpha learningRate beta2 l2Decay kellyExposureDivisor noiseScale kellyRuinWealthFloor : Int
open Hyper public

withHyper :
  ∀ {a : Set} -> Hyper ->
  (Int -> Int -> Int -> Int -> Int -> Int -> Int ->
   Int -> Int -> Int -> Int -> Int -> a) -> a
withHyper
  (MkHyper q1 sh gm la t alpha lr b2 wd exposureDivisor sigma logFloor) k =
  k q1 sh gm la t alpha lr b2 wd exposureDivisor sigma logFloor

{-# COMPILE AGDA2HS Hyper #-}
{-# COMPILE AGDA2HS withHyper #-}

champHyper : Hyper
champHyper =
  MkHyper 67108864 26 66437775 63753421 67108864 67108864
    67109 67105509 6711 134217728 33554432 67

{-# COMPILE AGDA2HS champHyper #-}

record ParamState : Set where
  no-eta-equality; pattern
  constructor MkParam
  field
    pWeight pTrace pEnvelope : Int
open ParamState public

withParam : ∀ {a : Set} -> ParamState -> (Int -> Int -> Int -> a) -> a
withParam (MkParam w e g) k = k w e g

{-# COMPILE AGDA2HS ParamState #-}
{-# COMPILE AGDA2HS withParam #-}

data MinGruFrame : Set where
  MkMinGruFrame : Int -> Int -> List Int -> MinGruFrame

{-# COMPILE AGDA2HS MinGruFrame #-}

withMinGruFrame :
  ∀ {a : Set} -> MinGruFrame ->
  (Int -> Int -> List Int -> a) -> a
withMinGruFrame (MkMinGruFrame x0 x1 noise) k = k x0 x1 noise

{-# COMPILE AGDA2HS withMinGruFrame #-}

data Model : Set where
  MkModel :
    List ParamState -> List MinGruFrame ->
    Int -> Int -> Bool -> Int -> Model

{-# COMPILE AGDA2HS Model #-}

withModel :
  ∀ {a : Set} -> Model ->
  (List ParamState -> List MinGruFrame ->
   Int -> Int -> Bool -> Int -> a) -> a
withModel (MkModel ps frames lp qOld pending action) k =
  k ps frames lp qOld pending action

{-# COMPILE AGDA2HS withModel #-}

modelAction : Model -> Int
modelAction (MkModel _ _ _ _ _ action) = action

{-# COMPILE AGDA2HS modelAction #-}

data MinGruStep : Set where
  MkMinGruStep : Int -> Int -> MinGruStep

{-# COMPILE AGDA2HS MinGruStep #-}

minGruApplyStep : MinGruStep -> Int -> Int
minGruApplyStep (MkMinGruStep gate candidate) state =
  state + qmulAff 26 gate (candidate - state)

minGruApplySteps : List MinGruStep -> Int -> Int
minGruApplySteps [] state = state
minGruApplySteps (step ∷ steps) state =
  minGruApplySteps steps (minGruApplyStep step state)

appendMinGruSteps : List MinGruStep -> List MinGruStep -> List MinGruStep
appendMinGruSteps [] ys = ys
appendMinGruSteps (x ∷ xs) ys = x ∷ appendMinGruSteps xs ys

{-# COMPILE AGDA2HS minGruApplyStep #-}
{-# COMPILE AGDA2HS minGruApplySteps #-}
{-# COMPILE AGDA2HS appendMinGruSteps #-}



optimizerNoiseListQ26 :
  Int -> Int -> Int -> Int -> Int -> Bool -> Int -> List Int
optimizerNoiseListQ26 key0 key1 episode stepIndex site anti count =
  go 0 count
  where
    go : Int -> Int -> List Int
    go index remaining =
      if remaining <= 0 then []
      else
        let raw = philox4Q26 key0 key1 episode stepIndex site index
            value = philoxFirstQ26 raw
            noise = hsSelectInt anti (0 - value) value
        in noise ∷ go (index + 1) (remaining - 1)

{-# COMPILE AGDA2HS optimizerNoiseListQ26 #-}

-- Fixed-point scale is inferred from qOne = 2^qShift; no runtime format choice.
qShiftOf : Int -> Int
qShiftOf qOne = 63 - hsCountLeadingZeros (hsMaxInt 1 qOne)

lnTwoFixed : Int -> Int
lnTwoFixed qOne = qdivAff 0 (69314718 * qOne + 50000000) 100000000

polyEvalFixed : Int -> List Int -> Int -> Int
polyEvalFixed _ [] _ = 0
polyEvalFixed qShift (c ∷ cs) x =
  c + qmulAff qShift x (polyEvalFixed qShift cs x)

-- Symmetric ln(2) reduction followed by the diagonal [3/3] Padé approximant.
-- k = floor(x/ln(2) + 1/2), hence |r| <= ln(2)/2 and
-- exp(-x) = 2^(-k) * exp(-r). The [3/3] rational is the standard
-- (120 - 60r + 12r^2 - r^3) / (120 + 60r + 12r^2 + r^3).
expNegAff : Int -> Int -> Int
expNegAff qOne magnitude =
  let qShift = qShiftOf qOne
      lnTwo = lnTwoFixed qOne
      safeMagnitude = minIntAff (8 * qOne) (hsMaxInt 0 magnitude)
      exponent = intDivAff (safeMagnitude + hsShiftR lnTwo 1) lnTwo
      remainder = safeMagnitude - exponent * lnTwo
      remainder2 = qmulAff qShift remainder remainder
      remainder3 = qmulAff qShift remainder2 remainder
      numerator = 120 * qOne - 60 * remainder + 12 * remainder2 - remainder3
      denominator = 120 * qOne + 60 * remainder + 12 * remainder2 + remainder3
      expNegativeReduced = qdivAff qShift numerator denominator
  in hsShiftR expNegativeReduced exponent

sigmoidAff : Int -> Int -> Int
sigmoidAff qOne x =
  let exponential = expNegAff qOne (absAff x)
      denominator = qOne + exponential
  in if x < 0
       then qdivAff (qShiftOf qOne) exponential denominator
       else qdivAff (qShiftOf qOne) qOne denominator

sigmoidSlopeAff : Int -> Int -> Int
sigmoidSlopeAff qOne x =
  let probability = sigmoidAff qOne x
  in qmulAff (qShiftOf qOne) probability (qOne - probability)

pufferCandidateAff : Int -> Int -> Int
pufferCandidateAff qOne x =
  if x < 0 then sigmoidAff qOne x else x + hsShiftR qOne 1

{-# COMPILE AGDA2HS qShiftOf #-}
{-# COMPILE AGDA2HS lnTwoFixed #-}
{-# COMPILE AGDA2HS polyEvalFixed #-}
{-# COMPILE AGDA2HS expNegAff #-}
{-# COMPILE AGDA2HS sigmoidAff #-}
{-# COMPILE AGDA2HS sigmoidSlopeAff #-}
{-# COMPILE AGDA2HS pufferCandidateAff #-}

qlogUnitAff : Int -> Int -> Int -> Int
qlogUnitAff qOne pFixed lnEps =
  let qShift = qShiftOf qOne
      p = hsMaxInt pFixed lnEps
      k = (64 - hsCountLeadingZeros (hsMaxInt p 1) - 1) - qShift
      m = if k < 0 then hsShiftL p (0 - k) else hsShiftR p k
      t = qdivAff qShift (m - qOne) (m + qOne)
      t2 = qmulAff qShift t t
      -- ln(m) = 2*atanh(t); coefficients are generated at active scale.
      polynomial =
        polyEvalFixed qShift
          ( qdivAff qShift 1 3 ∷ qdivAff qShift 1 5 ∷
            qdivAff qShift 1 7 ∷ qdivAff qShift 1 9 ∷
            qdivAff qShift 1 11 ∷ qdivAff qShift 1 13 ∷
            qdivAff qShift 1 15 ∷ [] ) t2
      logMantissa =
        hsShiftL
          (qmulAff qShift t (qOne + qmulAff qShift t2 polynomial))
          1
  in k * lnTwoFixed qOne + logMantissa

kellyExposureQ26 : Int -> Int -> Int
kellyExposureQ26 qOne exposureDivisor =
  qdivAff (qShiftOf qOne) qOne (hsMaxInt qOne exposureDivisor)

kellyGrossWealthQ26 : Int -> Int -> Int -> Int
kellyGrossWealthQ26 qOne exposureDivisor simpleReturn =
  qOne + qmulAff (qShiftOf qOne) (kellyExposureQ26 qOne exposureDivisor) simpleReturn

kellyReturnAdmissibleQ26 : Int -> Int -> Int -> Bool
kellyReturnAdmissibleQ26 qOne exposureDivisor simpleReturn =
  kellyGrossWealthQ26 qOne exposureDivisor simpleReturn > 0

-- log(1 + f*R), where f = 1/exposureDivisor and R uses qOne's fixed-point scale.
-- Positive wealth is never clipped. The configured floor is used only as a
-- finite sentinel when the supplied return would cause ruin.
kellyLogGrowthAff : Int -> Int -> Int -> Int -> Int
kellyLogGrowthAff qOne exposureDivisor simpleReturn kellyRuinWealthFloor =
  let grossWealth =
        kellyGrossWealthQ26 qOne exposureDivisor simpleReturn
  in if grossWealth > 0
       then qlogUnitAff qOne grossWealth 1
       else qlogUnitAff qOne (hsMaxInt 1 kellyRuinWealthFloor) 1

sparsemaxQLogDualZeroAff : Int -> Int -> Int
sparsemaxQLogDualZeroAff qOne probability = probability - qOne

@0 sparsemaxQLogDualZeroAtZero : sparsemaxQLogDualZeroAff 67108864 0 ≡ (0 - 67108864)
sparsemaxQLogDualZeroAtZero = refl

@0 sparsemaxQLogDualZeroAtOne : sparsemaxQLogDualZeroAff 67108864 67108864 ≡ 0
sparsemaxQLogDualZeroAtOne = refl

{-# COMPILE AGDA2HS sparsemaxQLogDualZeroAff #-}

{-# COMPILE AGDA2HS qlogUnitAff #-}
{-# COMPILE AGDA2HS kellyExposureQ26 #-}
{-# COMPILE AGDA2HS kellyGrossWealthQ26 #-}
{-# COMPILE AGDA2HS kellyReturnAdmissibleQ26 #-}
{-# COMPILE AGDA2HS kellyLogGrowthAff #-}

-- Marsaglia polar sampling in Q26. Each accepted pair supplies two
-- independent standard-normal values without trigonometric evaluation.
-- A 64-attempt bound makes the extracted function total; the zero-pair
-- fallback is reachable only after an extraordinarily unlikely rejection run.
sqrtQ26Aff : Int -> Int
sqrtQ26Aff radicand =
  -- sqrt(radicand * 2^26) = 2^8 * sqrt(radicand * 2^10).
  -- This scaling keeps the intermediate within signed 64-bit range for the
  -- radius-clamped polar factor.
  hsShiftL (integerSqrtAff (hsShiftL (hsMaxInt 0 radicand) 10)) 8

normalPolarAttemptQ26 :
  Nat -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int × Int
normalPolarAttemptQ26 zero _ _ _ _ _ _ _ _ = (0 , 0)
normalPolarAttemptQ26 (suc fuel) qOne key0 key1 episode stepIndex site
  baseBlock attempt =
  let random = philox4Q26 key0 key1 episode stepIndex site (baseBlock + attempt)
      u = philoxFirstQ26 random
      v = philoxSecondQ26 random
      radius = qmulAff 26 u u + qmulAff 26 v v
  in if radius <= 0 || radius >= qOne
       then normalPolarAttemptQ26 fuel qOne key0 key1 episode stepIndex site
              baseBlock (attempt + 1)
       else
         let safeRadius = hsMaxInt 67 radius
             logRadius = qlogUnitAff qOne safeRadius 67
             factorSquared = qdivAff 26 (0 - 2 * logRadius) safeRadius
             factor = sqrtQ26Aff factorSquared
         in (qmulAff 26 u factor , qmulAff 26 v factor)

normalMarsagliaPolarPairQ26 :
  Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int × Int
normalMarsagliaPolarPairQ26 qOne key0 key1 episode stepIndex site pairIndex =
  normalPolarAttemptQ26 64 qOne key0 key1 episode stepIndex site
    (pairIndex * 64) 0

normalMarsagliaPolarQ26 :
  Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int
normalMarsagliaPolarQ26 qOne key0 key1 episode stepIndex site sampleIndex =
  let pairIndex = intDivAff sampleIndex 2
      useSecond = sampleIndex - pairIndex * 2 == 1
  in withPair
       (normalMarsagliaPolarPairQ26 qOne key0 key1 episode stepIndex site pairIndex)
       (λ first second -> hsSelectInt useSecond second first)

{-# COMPILE AGDA2HS sqrtQ26Aff #-}
{-# COMPILE AGDA2HS normalPolarAttemptQ26 #-}
{-# COMPILE AGDA2HS normalMarsagliaPolarPairQ26 #-}
{-# COMPILE AGDA2HS normalMarsagliaPolarQ26 #-}

sqrtUnitPwlQ26 : Int -> Int
sqrtUnitPwlQ26 input =
  let x = minIntAff 67108864 (hsMaxInt 0 input)
  in if x < 16777216 then x * 2
     else if x < 33554432
       then 33554432 + qmulAff 26 55670000 (x - 16777216)
     else if x < 50331648
       then 47453133 + qmulAff 26 42655365 (x - 33554432)
     else 58117981 + qmulAff 26 35964210 (x - 50331648)

signedSqrtNormalQ26 : Int -> Int
signedSqrtNormalQ26 x =
  let unit = qmulAff 26 (absAff x) 11184811
      root = qmulAff 26 164382475 (sqrtUnitPwlQ26 unit)
  in hsSelectInt (x < 0) (0 - root) root

{-# COMPILE AGDA2HS sqrtUnitPwlQ26 #-}
{-# COMPILE AGDA2HS signedSqrtNormalQ26 #-}

factorizedNoisePairQ26 :
  Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int
factorizedNoisePairQ26 key0 key1 episode stepIndex site inputBlock outputBlock =
  qmulAff 26
    (signedSqrtNormalQ26 (normalMarsagliaPolarQ26 67108864 key0 key1 episode stepIndex site inputBlock))
    (signedSqrtNormalQ26 (normalMarsagliaPolarQ26 67108864 key0 key1 episode stepIndex site outputBlock))

factorizedBiasNoiseQ26 :
  Int -> Int -> Int -> Int -> Int -> Int -> Bool -> Int
factorizedBiasNoiseQ26 key0 key1 episode stepIndex site outputBlock anti =
  let outputNoise =
        signedSqrtNormalQ26
          (normalMarsagliaPolarQ26 67108864 key0 key1 episode stepIndex site outputBlock)
  in hsSelectInt anti (0 - outputNoise) outputNoise

actionNoiseListQ26 :
  Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
  Bool -> List Int
actionNoiseListQ26 key0 key1 episode stepIndex site index count inputNoise anti =
  if count <= 0 then []
  else
    let outputNoise =
          signedSqrtNormalQ26
            (normalMarsagliaPolarQ26 67108864 key0 key1 episode stepIndex site (index + 1))
        rawWeight = qmulAff 26 inputNoise outputNoise
        weightNoise = hsSelectInt anti (0 - rawWeight) rawWeight
        biasNoise = hsSelectInt anti (0 - outputNoise) outputNoise
    in weightNoise ∷ biasNoise ∷
       actionNoiseListQ26 key0 key1 episode stepIndex site
         (index + 1) (count - 1) inputNoise anti

modelNoiseVectorQ26 :
  Int -> Int -> Int -> Int -> Int -> Int -> Bool -> List Int
modelNoiseVectorQ26 key0 key1 episode stepIndex site actionCount anti =
  let encOut = signedSqrtNormalQ26
        (normalMarsagliaPolarQ26 67108864 key0 key1 episode stepIndex (site + 1) 2)
      enc0In = signedSqrtNormalQ26
        (normalMarsagliaPolarQ26 67108864 key0 key1 episode stepIndex (site + 1) 0)
      enc1In = signedSqrtNormalQ26
        (normalMarsagliaPolarQ26 67108864 key0 key1 episode stepIndex (site + 1) 1)
      encBias = hsSelectInt anti (0 - encOut) encOut
      candidateW = factorizedNoisePairQ26 key0 key1 episode stepIndex (site + 2) 0 1
      candidateB = factorizedBiasNoiseQ26 key0 key1 episode stepIndex (site + 2) 1 anti
      gateW = factorizedNoisePairQ26 key0 key1 episode stepIndex (site + 3) 0 1
      gateB = factorizedBiasNoiseQ26 key0 key1 episode stepIndex (site + 3) 1 anti
      highwayW = factorizedNoisePairQ26 key0 key1 episode stepIndex (site + 4) 0 1
      highwayB = factorizedBiasNoiseQ26 key0 key1 episode stepIndex (site + 4) 1 anti
      encW0Raw = qmulAff 26 enc0In encOut
      encW1Raw = qmulAff 26 enc1In encOut
      encW0 = hsSelectInt anti (0 - encW0Raw) encW0Raw
      encW1 = hsSelectInt anti (0 - encW1Raw) encW1Raw
      actionInput = signedSqrtNormalQ26
        (normalMarsagliaPolarQ26 67108864 key0 key1 episode stepIndex (site + 5) 0)
      actions = actionNoiseListQ26 key0 key1 episode stepIndex (site + 5)
                  0 actionCount actionInput anti
  in encW0 ∷ encW1 ∷ encBias ∷
     candidateW ∷ candidateB ∷ gateW ∷ gateB ∷
     highwayW ∷ highwayB ∷ actions

{-# COMPILE AGDA2HS factorizedNoisePairQ26 #-}
{-# COMPILE AGDA2HS actionNoiseListQ26 #-}
{-# COMPILE AGDA2HS modelNoiseVectorQ26 #-}



data CotIndex : Set where
  CotIndexZero : CotIndex
  CotIndexSuc : CotIndex -> CotIndex

{-# COMPILE AGDA2HS CotIndex #-}

cotIndexOfInt : Int -> CotIndex
cotIndexOfInt n =
  if n <= 0 then CotIndexZero else CotIndexSuc (cotIndexOfInt (n - 1))

data CotExpr : Set where
  CotConst : Int -> CotExpr
  CotVar : CotIndex -> Int -> CotExpr
  CotAdd : CotExpr -> CotExpr -> CotExpr
  CotNeg : CotExpr -> CotExpr
  CotQmul : Int -> CotExpr -> CotExpr -> CotExpr
  CotSigmoid : Int -> CotExpr -> CotExpr
  CotPufferCandidate : Int -> CotExpr -> CotExpr

{-# COMPILE AGDA2HS CotExpr #-}

data CotTape : Set where
  TapeConst : CotTape
  TapeVar : CotIndex -> CotTape
  TapeAdd : CotTape -> CotTape -> CotTape
  TapeNeg : CotTape -> CotTape
  TapeQmul : Int -> CotTape -> CotTape -> Int -> Int -> CotTape
  TapeSigmoid : CotTape -> Int -> CotTape
  TapePufferCandidate : CotTape -> Int -> CotTape

{-# COMPILE AGDA2HS CotTape #-}

data CotFuel : Set where
  CotFuelZero : CotFuel
  CotFuelSuc : CotFuel -> CotFuel

{-# COMPILE AGDA2HS CotFuel #-}

cotFuelAdd : CotFuel -> CotFuel -> CotFuel
cotFuelAdd CotFuelZero b = b
cotFuelAdd (CotFuelSuc a) b = CotFuelSuc (cotFuelAdd a b)

data CotTapeResult : Set where
  MkCotTapeResult : CotTape -> CotFuel -> Int -> CotTapeResult

{-# COMPILE AGDA2HS CotTapeResult #-}

withCotTapeResult :
  ∀ {a : Set} -> CotTapeResult -> (CotTape -> CotFuel -> Int -> a) -> a
withCotTapeResult (MkCotTapeResult tape fuel value) k = k tape fuel value

{-# COMPILE AGDA2HS withCotTapeResult #-}

cotTape : CotExpr -> CotTapeResult
cotTape (CotConst value) = MkCotTapeResult TapeConst (CotFuelSuc CotFuelZero) value
cotTape (CotVar index value) =
  MkCotTapeResult (TapeVar index) (CotFuelSuc CotFuelZero) value
cotTape (CotAdd left right) =
  withCotTapeResult (cotTape left) (\ l lf lv ->
    withCotTapeResult (cotTape right) (\ r rf rv ->
      MkCotTapeResult (TapeAdd l r) (CotFuelSuc (cotFuelAdd lf rf)) (lv + rv)))
cotTape (CotNeg expr) =
  withCotTapeResult (cotTape expr) (\ tape fuel value ->
    MkCotTapeResult (TapeNeg tape) (CotFuelSuc fuel) (0 - value))
cotTape (CotQmul sh left right) =
  withCotTapeResult (cotTape left) (\ l lf lv ->
    withCotTapeResult (cotTape right) (\ r rf rv ->
      MkCotTapeResult (TapeQmul sh l r lv rv)
        (CotFuelSuc (cotFuelAdd lf rf)) (qmulAff sh lv rv)))
cotTape (CotSigmoid qOne expr) =
  withCotTapeResult (cotTape expr) (\ tape fuel value ->
    let probability = sigmoidAff qOne value
        slope = qmulAff 26 probability (qOne - probability)
    in MkCotTapeResult (TapeSigmoid tape slope)
         (CotFuelSuc fuel) probability)
cotTape (CotPufferCandidate qOne expr) =
  withCotTapeResult (cotTape expr) (\ tape fuel value ->
    let slope =
          if value < 0 then sigmoidSlopeAff qOne value else qOne
        candidate = pufferCandidateAff qOne value
    in MkCotTapeResult (TapePufferCandidate tape slope)
         (CotFuelSuc fuel) candidate)

{-# COMPILE AGDA2HS cotTape #-}

cotZeros : List Int -> List Int
cotZeros [] = []
cotZeros (_ ∷ xs) = 0 ∷ cotZeros xs

cotangentAccumulate : CotIndex -> Int -> List Int -> List Int
cotangentAccumulate _ _ [] = []
cotangentAccumulate CotIndexZero dy (x ∷ xs) = (x + dy) ∷ xs
cotangentAccumulate (CotIndexSuc index) dy (x ∷ xs) =
  x ∷ cotangentAccumulate index dy xs

{-# COMPILE AGDA2HS cotangentAccumulate #-}

cotangentWorklist :
  CotFuel -> List Int -> List (CotTape × Int) -> List Int
cotangentWorklist CotFuelZero acc _ = acc
cotangentWorklist (CotFuelSuc _) acc [] = acc
cotangentWorklist (CotFuelSuc fuel) acc ((TapeConst , _) ∷ work) =
  cotangentWorklist fuel acc work
cotangentWorklist (CotFuelSuc fuel) acc ((TapeVar index , dy) ∷ work) =
  cotangentWorklist fuel (cotangentAccumulate index dy acc) work
cotangentWorklist (CotFuelSuc fuel) acc ((TapeAdd left right , dy) ∷ work) =
  split2 dy (\ dy0 dy1 ->
    cotangentWorklist fuel acc ((left , dy0) ∷ (right , dy1) ∷ work))
cotangentWorklist (CotFuelSuc fuel) acc ((TapeNeg child , dy) ∷ work) =
  cotangentWorklist fuel acc ((child , 0 - dy) ∷ work)
cotangentWorklist (CotFuelSuc fuel) acc
  ((TapeQmul sh left right lv rv , dy) ∷ work) =
  split2 dy (\ dy0 dy1 ->
    cotangentWorklist fuel acc
      ((left , qmulAff sh dy0 rv) ∷ (right , qmulAff sh dy1 lv) ∷ work))
cotangentWorklist (CotFuelSuc fuel) acc
  ((TapeSigmoid child slope , dy) ∷ work) =
  cotangentWorklist fuel acc ((child , qmulAff 26 dy slope) ∷ work)
cotangentWorklist (CotFuelSuc fuel) acc
  ((TapePufferCandidate child slope , dy) ∷ work) =
  cotangentWorklist fuel acc ((child , qmulAff 26 dy slope) ∷ work)

{-# COMPILE AGDA2HS cotangentWorklist #-}

iterativeCotangents : CotExpr -> List Int -> Int -> List Int
iterativeCotangents expression zeroShape seed =
  withCotTapeResult (cotTape expression) (\ tape fuel _ ->
    cotangentWorklist fuel (cotZeros zeroShape) ((tape , seed) ∷ []))

{-# COMPILE AGDA2HS iterativeCotangents #-}

paramWeights : List ParamState -> List Int
paramWeights [] = []
paramWeights (mu ∷ sigma ∷ rest) =
  withParam mu (\ wMu _ _ ->
    withParam sigma (\ wSigma _ _ -> wMu ∷ wSigma ∷ paramWeights rest))
paramWeights _ = []

cotIndexAtParam : Int -> CotIndex
cotIndexAtParam n = cotIndexOfInt n

cotParamValue : Int -> List ParamState -> Int
cotParamValue index params =
  listAtInt index 0 (paramWeights params)


cotNoisyWeight : Int -> Int -> List ParamState -> CotExpr
cotNoisyWeight index noise params =
  let muIndex = index * 2
      sigmaIndex = muIndex + 1
      muValue = cotParamValue muIndex params
      sigmaValue = cotParamValue sigmaIndex params
  in CotAdd
       (CotVar (cotIndexAtParam muIndex) muValue)
       (CotQmul 26 (CotVar (cotIndexAtParam sigmaIndex) sigmaValue)
         (CotConst noise))

cotFrameNoise : Int -> List Int -> Int
cotFrameNoise index noise = listAtInt index 0 noise

cotEncoderExpr :
  Int -> List ParamState -> MinGruFrame -> CotExpr
cotEncoderExpr qShift params frame =
  withMinGruFrame frame (\ x0 x1 noise ->
    CotAdd
      (CotAdd
        (CotQmul qShift (cotNoisyWeight 0 (cotFrameNoise 0 noise) params)
          (CotConst x0))
        (CotQmul qShift (cotNoisyWeight 1 (cotFrameNoise 1 noise) params)
          (CotConst x1)))
      (cotNoisyWeight 2 (cotFrameNoise 2 noise) params))

cotMinGruStateStepExpr :
  Int -> Int -> List ParamState -> MinGruFrame -> CotExpr -> CotExpr
cotMinGruStateStepExpr qOne qShift params frame previous =
  withMinGruFrame frame (\ _ _ noise ->
    let encoded = cotEncoderExpr qShift params frame
        candidate =
          CotPufferCandidate qOne
            (CotAdd
              (CotQmul qShift
                (cotNoisyWeight 3 (cotFrameNoise 3 noise) params) encoded)
              (cotNoisyWeight 4 (cotFrameNoise 4 noise) params))
        gate =
          CotSigmoid qOne
            (CotAdd
              (CotQmul qShift
                (cotNoisyWeight 5 (cotFrameNoise 5 noise) params) encoded)
              (cotNoisyWeight 6 (cotFrameNoise 6 noise) params))
    in CotAdd previous
         (CotQmul qShift gate (CotAdd candidate (CotNeg previous))))

minGruSequenceStateFrom :
  Int -> Int -> List ParamState -> CotExpr -> List MinGruFrame -> CotExpr
minGruSequenceStateFrom _ _ _ state [] = state
minGruSequenceStateFrom qOne qShift params state (frame ∷ frames) =
  minGruSequenceStateFrom qOne qShift params
    (cotMinGruStateStepExpr qOne qShift params frame state) frames

minGruSequenceStateExpr :
  Int -> Int -> List ParamState -> List MinGruFrame -> CotExpr
minGruSequenceStateExpr qOne qShift params frames =
  minGruSequenceStateFrom qOne qShift params (CotConst 0) frames

splitLastMinGruFrame :
  List MinGruFrame -> List MinGruFrame × MinGruFrame
splitLastMinGruFrame [] = ([] , MkMinGruFrame 0 0 [])
splitLastMinGruFrame (frame ∷ []) = ([] , frame)
splitLastMinGruFrame (frame ∷ frames) =
  withPair (splitLastMinGruFrame frames) (\ prefix last ->
    (frame ∷ prefix , last))

minGruSequenceOutputExpr :
  Int -> Int -> List ParamState -> List MinGruFrame -> CotExpr
minGruSequenceOutputExpr qOne qShift params frames =
  withPair (splitLastMinGruFrame frames) (\ prefix last ->
    withMinGruFrame last (\ _ _ noise ->
      let previous = minGruSequenceStateExpr qOne qShift params prefix
          encoded = cotEncoderExpr qShift params last
          candidate =
            CotPufferCandidate qOne
              (CotAdd
                (CotQmul qShift
                  (cotNoisyWeight 3 (cotFrameNoise 3 noise) params) encoded)
                (cotNoisyWeight 4 (cotFrameNoise 4 noise) params))
          gate =
            CotSigmoid qOne
              (CotAdd
                (CotQmul qShift
                  (cotNoisyWeight 5 (cotFrameNoise 5 noise) params) encoded)
                (cotNoisyWeight 6 (cotFrameNoise 6 noise) params))
          nextState =
            CotAdd previous
              (CotQmul qShift gate (CotAdd candidate (CotNeg previous)))
          highway =
            CotSigmoid qOne
              (CotAdd
                (CotQmul qShift
                  (cotNoisyWeight 7 (cotFrameNoise 7 noise) params) encoded)
                (cotNoisyWeight 8 (cotFrameNoise 8 noise) params))
      in CotAdd
           (CotQmul qShift highway nextState)
           (CotQmul qShift (CotAdd (CotConst qOne) (CotNeg highway)) encoded)))

minGruSequenceQExpr :
  Int -> Int -> List ParamState -> List MinGruFrame -> Int -> CotExpr
minGruSequenceQExpr qOne qShift params frames action =
  withPair (splitLastMinGruFrame frames) (\ _ last ->
    withMinGruFrame last (\ _ _ noise ->
      CotAdd
        (CotQmul qShift
          (cotNoisyWeight (9 + 2 * action) (cotFrameNoise (9 + 2 * action) noise) params)
          (minGruSequenceOutputExpr qOne qShift params frames))
        (cotNoisyWeight (10 + 2 * action) (cotFrameNoise (10 + 2 * action) noise) params)))

evalCotExpr : CotExpr -> Int
evalCotExpr expression =
  withCotTapeResult (cotTape expression) (\ _ _ value -> value)

minGruSequenceQValue :
  Int -> Int -> List ParamState -> List MinGruFrame -> Int -> Int
minGruSequenceQValue qOne qShift params frames action =
  evalCotExpr (minGruSequenceQExpr qOne qShift params frames action)

minGruSequenceQValues :
  Int -> Int -> List ParamState -> List MinGruFrame -> Int -> Int -> List Int
minGruSequenceQValues qOne qShift params frames action count =
  if count <= 0 then []
  else minGruSequenceQValue qOne qShift params frames action ∷
       minGruSequenceQValues qOne qShift params frames (action + 1) (count - 1)

minGruSequenceCotangents :
  Int -> Int -> List ParamState -> List MinGruFrame -> Int -> List Int
minGruSequenceCotangents qOne qShift params frames action =
  iterativeCotangents
    (minGruSequenceQExpr qOne qShift params frames action)
    (listZerosInt (listLengthInt params))
    67108864

{-# COMPILE AGDA2HS minGruSequenceStateExpr #-}
{-# COMPILE AGDA2HS minGruSequenceOutputExpr #-}
{-# COMPILE AGDA2HS minGruSequenceQExpr #-}
{-# COMPILE AGDA2HS minGruSequenceQValue #-}
{-# COMPILE AGDA2HS minGruSequenceQValues #-}
{-# COMPILE AGDA2HS minGruSequenceCotangents #-}

data SparseAction : Set where
  MkSparseAction : Int -> Int -> Int -> SparseAction

{-# COMPILE AGDA2HS SparseAction #-}

withSparseAction :
  ∀ {a : Set} -> SparseAction -> (Int -> Int -> Int -> a) -> a
withSparseAction (MkSparseAction action score probability) k =
  k action score probability

{-# COMPILE AGDA2HS withSparseAction #-}

sortInsertDesc : Int -> List Int -> List Int
sortInsertDesc value [] = value ∷ []
sortInsertDesc value (x ∷ xs) =
  if x < value then value ∷ x ∷ xs else x ∷ sortInsertDesc value xs

sortDescInt : List Int -> List Int
sortDescInt [] = []
sortDescInt (x ∷ xs) = sortInsertDesc x (sortDescInt xs)

sparseThresholdDesc : Int -> Int -> List Int -> Int
sparseThresholdDesc total support [] =
  if support <= 0 then 0 else qdivAff 0 (total - 67108864) support
sparseThresholdDesc total support (x ∷ xs) =
  let candidate = qdivAff 0 (total + x - 67108864) (support + 1)
  in if x > candidate
       then sparseThresholdDesc (total + x) (support + 1) xs
       else if support <= 0 then 0
            else qdivAff 0 (total - 67108864) support

sparseRawProbs : Int -> List Int -> List Int
sparseRawProbs _ [] = []
sparseRawProbs tau (q ∷ qs) =
  hsMaxInt 0 (q - tau) ∷ sparseRawProbs tau qs

scaleSparseProbs : Int -> List Int -> List Int
scaleSparseProbs _ [] = []
scaleSparseProbs total (p ∷ ps) =
  qdivAff 26 p total ∷ scaleSparseProbs total ps

addSparseResidual : Int -> List Int -> List Int
addSparseResidual _ [] = []
addSparseResidual residual (p ∷ ps) =
  if p > 0 then (p + residual) ∷ ps
  else p ∷ addSparseResidual residual ps

normalizeSparseProbs : List Int -> List Int
normalizeSparseProbs [] = []
normalizeSparseProbs raw =
  let total = listSumInt raw
  in if total <= 0 then 67108864 ∷ listZerosInt (listLengthInt raw - 1)
     else
       let scaled = scaleSparseProbs total raw
           residual = 67108864 - listSumInt scaled
       in addSparseResidual residual scaled

sparsemaxProbsAff : Int -> List Int -> List Int
sparsemaxProbsAff _ [] = []
sparsemaxProbsAff tau scores =
  let sorted = sortDescInt scores
      threshold = sparseThresholdDesc 0 0 sorted
  in normalizeSparseProbs (sparseRawProbs threshold scores)

{-# COMPILE AGDA2HS sortInsertDesc #-}
{-# COMPILE AGDA2HS sortDescInt #-}
{-# COMPILE AGDA2HS sparsemaxProbsAff #-}

sampleSparseGo :
  List Int -> List Int -> Int -> Int -> Int -> Int -> Int -> SparseAction
sampleSparseGo [] [] action _ _ lastScore lastProb =
  MkSparseAction (hsMaxInt 0 (action - 1)) lastScore lastProb
sampleSparseGo (score ∷ scores) (prob ∷ probs) action uniform cumulative lastScore lastProb =
  let nextCumulative = cumulative + prob
  in if uniform < nextCumulative then MkSparseAction action score prob
     else sampleSparseGo scores probs (action + 1) uniform nextCumulative score prob
sampleSparseGo _ _ action _ _ lastScore lastProb =
  MkSparseAction (hsMaxInt 0 (action - 1)) lastScore lastProb

sampleSparsemaxAff :
  Int -> Int -> List Int -> List Int -> SparseAction
sampleSparsemaxAff qOne uniform scores probabilities =
  let u = hsSelectInt (uniform < 0) (uniform + qOne) uniform
  in sampleSparseGo scores probabilities 0 u 0 0 0

{-# COMPILE AGDA2HS sampleSparsemaxAff #-}

paramPairCount : List ParamState -> Int
paramPairCount [] = 0
paramPairCount (_ ∷ _ ∷ rest) = 1 + paramPairCount rest
paramPairCount _ = 0

scaleSparseScores : Int -> List Int -> List Int
scaleSparseScores _ [] = []
scaleSparseScores tau (q ∷ qs) =
  qdivAff 26 q (hsMaxInt tau 1) ∷ scaleSparseScores tau qs

initialParamStates : List Int -> List Int -> List ParamState
initialParamStates [] [] = []
initialParamStates (mean ∷ means) (sigma ∷ sigmas) =
  MkParam mean 0 0 ∷ MkParam sigma 0 0 ∷
  initialParamStates means sigmas
initialParamStates _ _ = []

natEq : Nat -> Nat -> Bool
natEq zero zero = True
natEq zero (suc _) = False
natEq (suc _) zero = False
natEq (suc n) (suc m) = natEq n m

natToInt : Nat -> Int
natToInt zero = 0
natToInt (suc n) = natToInt n + 1

-- A single pass computes exact quotient and remainder by twenty.
divMod20 : Nat -> Nat × Nat
divMod20 zero = (zero , zero)
divMod20 (suc n) =
  let previous = divMod20 n
      quotient = fst previous
      remainder = snd previous
  in if natEq remainder 19
       then (suc quotient , zero)
       else (quotient , suc remainder)

data SparseMask : Nat -> Nat -> Set where
  sparseMaskNil : SparseMask zero zero
  sparseMaskDrop : ∀ {n k} -> SparseMask n k -> SparseMask (suc n) k
  sparseMaskKeep : ∀ {n k} -> SparseMask n k -> SparseMask (suc n) (suc k)

{-# COMPILE AGDA2HS SparseMask #-}

data SparseMaskResult (n k : Nat) : Set where
  sparseMaskReady : SparseMask n k -> SparseMaskResult n k
  sparseMaskUnavailable : SparseMaskResult n k

{-# COMPILE AGDA2HS SparseMaskResult #-}

sparseMaskBits : ∀ {n k} -> SparseMask n k -> List Bool
sparseMaskBits sparseMaskNil = []
sparseMaskBits (sparseMaskDrop mask) = False ∷ sparseMaskBits mask
sparseMaskBits (sparseMaskKeep mask) = True ∷ sparseMaskBits mask

{-# COMPILE AGDA2HS sparseMaskBits #-}

@0 sparseMaskBitCount : List Bool -> Nat
sparseMaskBitCount [] = zero
sparseMaskBitCount (False ∷ bits) = sparseMaskBitCount bits
sparseMaskBitCount (True ∷ bits) = suc (sparseMaskBitCount bits)

@0 sparseMaskCardinality :
  ∀ {n k} (mask : SparseMask n k) ->
  sparseMaskBitCount (sparseMaskBits mask) ≡ k
sparseMaskCardinality sparseMaskNil = refl
sparseMaskCardinality (sparseMaskDrop mask) = sparseMaskCardinality mask
sparseMaskCardinality (sparseMaskKeep mask)
  rewrite sparseMaskCardinality mask = refl

sparseMaskDropResult :
  ∀ {n k} -> SparseMaskResult n k -> SparseMaskResult (suc n) k
sparseMaskDropResult (sparseMaskReady mask) =
  sparseMaskReady (sparseMaskDrop mask)
sparseMaskDropResult sparseMaskUnavailable = sparseMaskUnavailable

sparseMaskKeepResult :
  ∀ {n k} -> SparseMaskResult n k -> SparseMaskResult (suc n) (suc k)
sparseMaskKeepResult (sparseMaskReady mask) =
  sparseMaskReady (sparseMaskKeep mask)
sparseMaskKeepResult sparseMaskUnavailable = sparseMaskUnavailable

{-# COMPILE AGDA2HS sparseMaskDropResult #-}
{-# COMPILE AGDA2HS sparseMaskKeepResult #-}

-- Each coordinate uses a counter-addressed Philox draw.  Conditional
-- selection probability is remaining quota / remaining coordinates.  The
-- indexed result type forces the final mask to contain exactly k True bits.
sparseMaskKeepNext : Int -> Int -> Int -> Nat -> Nat -> Bool
sparseMaskKeepNext seed layer index slots selected =
  let randomWords =
        philox4Q26 seed (seed + 2654435769) 0 0 (703 + layer) index
      randomQ26 = philoxFirstQ26 randomWords + 67108864
      threshold =
        intDivAff
          (134217728 * natToInt selected)
          (natToInt slots)
  in randomQ26 < threshold

sparseMaskBuild :
  Int -> Int -> Int -> (slots selected : Nat) ->
  SparseMaskResult slots selected
sparseMaskBuild seed layer index zero zero =
  sparseMaskReady sparseMaskNil
sparseMaskBuild seed layer index zero (suc selected) =
  sparseMaskUnavailable
sparseMaskBuild seed layer index (suc slots) zero =
  sparseMaskDropResult
    (sparseMaskBuild seed layer (index + 1) slots zero)
sparseMaskBuild seed layer index (suc slots) (suc selected) =
  if sparseMaskKeepNext seed layer index (suc slots) (suc selected)
  then
    sparseMaskKeepResult
      (sparseMaskBuild seed layer (index + 1) slots selected)
  else
    sparseMaskDropResult
      (sparseMaskBuild seed layer (index + 1) slots (suc selected))

{-# COMPILE AGDA2HS sparseMaskKeepNext #-}
{-# COMPILE AGDA2HS sparseMaskBuild #-}

data SparseNetworkMask (actions total : Nat) : Set where
  mkSparseNetworkMask :
    ∀ {actionRetained} ->
    SparseMask 2 1 ->
    SparseMask 1 1 ->
    SparseMask 1 1 ->
    SparseMask 1 1 ->
    SparseMask actions actionRetained ->
    SparseNetworkMask actions
      (suc (suc (suc (suc actionRetained))))

{-# COMPILE AGDA2HS SparseNetworkMask #-}

data SparseNetworkMaskResult (actions total : Nat) : Set where
  sparseNetworkMaskReady :
    SparseNetworkMask actions total ->
    SparseNetworkMaskResult actions total
  sparseNetworkMaskUnavailable :
    SparseNetworkMaskResult actions total

{-# COMPILE AGDA2HS SparseNetworkMaskResult #-}

sparseNetworkMaskCombine :
  ∀ {actions actionRetained} ->
  SparseMaskResult 2 1 ->
  SparseMaskResult 1 1 ->
  SparseMaskResult 1 1 ->
  SparseMaskResult 1 1 ->
  SparseMaskResult actions actionRetained ->
  SparseNetworkMaskResult actions
    (suc (suc (suc (suc actionRetained))))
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
  Int -> (actions total : Nat) ->
  SparseNetworkMaskResult actions total
sparseNetworkMaskBuild seed actions
  (suc (suc (suc (suc actionRetained)))) =
    sparseNetworkMaskCombine
      (sparseMaskBuild seed 0 0 2 1)
      (sparseMaskBuild seed 1 0 1 1)
      (sparseMaskBuild seed 2 0 1 1)
      (sparseMaskBuild seed 3 0 1 1)
      (sparseMaskBuild seed 4 0 actions actionRetained)
sparseNetworkMaskBuild _ _ _ = sparseNetworkMaskUnavailable

{-# COMPILE AGDA2HS sparseNetworkMaskBuild #-}

appendMaskBits : List Bool -> List Bool -> List Bool
appendMaskBits [] right = right
appendMaskBits (bit ∷ left) right =
  bit ∷ appendMaskBits left right

{-# COMPILE AGDA2HS appendMaskBits #-}

sparseNetworkWeightBits :
  ∀ {actions total} ->
  SparseNetworkMask actions total -> List Bool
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

@0 sparseMaskBitCountAppend :
  (left right : List Bool) ->
  sparseMaskBitCount (appendMaskBits left right) ≡
  sparseMaskBitCount left + sparseMaskBitCount right
sparseMaskBitCountAppend [] right = refl
sparseMaskBitCountAppend (False ∷ left) right =
  sparseMaskBitCountAppend left right
sparseMaskBitCountAppend (True ∷ left) right
  rewrite sparseMaskBitCountAppend left right = refl

@0 sparseNetworkMaskCardinality :
  ∀ {actions total} (mask : SparseNetworkMask actions total) ->
  sparseMaskBitCount (sparseNetworkWeightBits mask) ≡ total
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

sparseActionParameterMask : List Bool -> List Bool
sparseActionParameterMask [] = []
sparseActionParameterMask (bit ∷ bits) =
  bit ∷ False ∷ sparseActionParameterMask bits

sparseNetworkParameterBits :
  ∀ {actions total} ->
  SparseNetworkMask actions total -> List Bool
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
                      sparseActionParameterMask (sparseMaskBits actionMask)))))


{-# COMPILE AGDA2HS sparseActionParameterMask #-}
{-# COMPILE AGDA2HS sparseNetworkParameterBits #-}

-- The mask is applied only during initialization. It is discarded after
-- construction, so every parameter remains eligible for later gradient updates.
applySparseMask : List Bool -> List Int -> List Int
applySparseMask [] [] = []
applySparseMask (True ∷ masks) (weight ∷ weights) =
  weight ∷ applySparseMask masks weights
applySparseMask (False ∷ masks) (_ ∷ weights) =
  0 ∷ applySparseMask masks weights
applySparseMask _ _ = []

{-# COMPILE AGDA2HS applySparseMask #-}

lecunSqrtThreeQ26 : Int
lecunSqrtThreeQ26 = 116235962

-- LeCun-uniform: U(-sqrt(3 / fanIn), sqrt(3 / fanIn)), in Q26.
uniformInitValue : Int -> Int -> Int -> Int
uniformInitValue seed index fanIn =
  let raw = philox4Q26 seed (seed + 2654435769) 0 0 701 index
      centered = philoxSecondQ26 raw
      scale = qmulAff 26 lecunSqrtThreeQ26 (invSqrtQ26 fanIn)
  in qmulAff 26 centered scale

ensureActionWeights : Int -> List Int -> List Int
ensureActionWeights seed [] = uniformInitValue seed 900 1 ∷ []
ensureActionWeights _ xs = xs

actionMeanValues : Int -> Int -> List Int -> List Int
actionMeanValues _ _ [] = []
actionMeanValues seed index (_ ∷ weights) =
  uniformInitValue seed index 1 ∷
  0 ∷
  actionMeanValues seed (index + 2) weights

networkMeanValues : Int -> List Int -> List Int
networkMeanValues seed actions =
  uniformInitValue seed 0 2 ∷
  uniformInitValue seed 1 2 ∷
  0 ∷
  uniformInitValue seed 3 1 ∷
  0 ∷
  uniformInitValue seed 5 1 ∷
  0 ∷
  uniformInitValue seed 7 1 ∷
  0 ∷
  actionMeanValues seed 9 actions

actionSigmaValues : Int -> Int -> List Int
actionSigmaValues weightSigma count =
  if count <= 0 then []
  else weightSigma ∷ 0 ∷ actionSigmaValues weightSigma (count - 1)

networkSigmaValues : Int -> Int -> List Int
networkSigmaValues stdInit actionCount =
  let encoderSigma = qmulAff 26 stdInit (invSqrtQ26 2)
  in encoderSigma ∷ encoderSigma ∷ 0 ∷
     stdInit ∷ 0 ∷ stdInit ∷ 0 ∷ stdInit ∷ 0 ∷
     actionSigmaValues stdInit actionCount

listLengthNat : ∀ {a : Set} -> List a -> Nat
listLengthNat [] = zero
listLengthNat (_ ∷ xs) = suc (listLengthNat xs)

{-# COMPILE AGDA2HS listLengthNat #-}

data SparseInitResult : Set where
  sparseInitReady : Model -> SparseInitResult
  sparseInitNonIntegralBudget : Int -> Int -> SparseInitResult
  sparseInitTooFewRetained : Int -> Int -> Int -> SparseInitResult
  sparseInitMaskUnavailable : Int -> Int -> SparseInitResult

{-# COMPILE AGDA2HS SparseInitResult #-}

finishSparseInit :
  Hyper -> Int -> (actions : List Int) -> (total retained : Nat) ->
  SparseNetworkMaskResult (listLengthNat actions) retained ->
  SparseInitResult
finishSparseInit _ _ actions total retained sparseNetworkMaskUnavailable =
  sparseInitMaskUnavailable (natToInt total) (natToInt retained)
finishSparseInit h seed actions total retained
  (sparseNetworkMaskReady mask) =
  withHyper h (\ _ _ _ _ _ _ _ _ _ _ noiseScale _ ->
    let maskBits = sparseNetworkParameterBits mask
        means = applySparseMask maskBits (networkMeanValues seed actions)
        sigmas =
          applySparseMask maskBits
            (networkSigmaValues noiseScale (listLengthInt actions))
        params = initialParamStates means sigmas
    in sparseInitReady (MkModel params [] 0 0 False 0))

{-# COMPILE AGDA2HS finishSparseInit #-}

initModel : Hyper -> Int -> List Int -> SparseInitResult
initModel h seed actionWeights =
  let actions = ensureActionWeights seed actionWeights
      actionCount = listLengthNat actions
      totalWeights = suc (suc (suc (suc (suc actionCount))))
      budget = divMod20 totalWeights
      retained = fst budget
      remainder = snd budget
  in if natEq remainder zero
       then if natLeBool 5 retained
         then
           finishSparseInit h seed actions totalWeights retained
             (sparseNetworkMaskBuild seed actionCount retained)
         else
           sparseInitTooFewRetained
             (natToInt totalWeights) (natToInt retained) 5
       else
         sparseInitNonIntegralBudget
           (natToInt totalWeights) (natToInt remainder)

{-# COMPILE AGDA2HS natEq #-}
{-# COMPILE AGDA2HS natToInt #-}
{-# COMPILE AGDA2HS divMod20 #-}
{-# COMPILE AGDA2HS uniformInitValue #-}
{-# COMPILE AGDA2HS ensureActionWeights #-}
{-# COMPILE AGDA2HS actionMeanValues #-}
{-# COMPILE AGDA2HS networkMeanValues #-}
{-# COMPILE AGDA2HS actionSigmaValues #-}
{-# COMPILE AGDA2HS networkSigmaValues #-}
{-# COMPILE AGDA2HS initModel #-}

sumTraceDot : List ParamState -> List Int -> Int
sumTraceDot [] _ = 0
sumTraceDot (_ ∷ _) [] = 0
sumTraceDot (p ∷ ps) (g ∷ gs) =
  withParam p (\ _ trace _ -> qmulAff 26 trace g + sumTraceDot ps gs)

dutchTraceParams :
  Int -> Int -> List ParamState -> List Int -> List ParamState
dutchTraceParams _ _ [] _ = []
dutchTraceParams _ _ (_ ∷ _) [] = []
dutchTraceParams gammaLambda correction (p ∷ ps) (g ∷ gs) =
  withParam p (\ w trace envelope ->
    MkParam w
      (qmulAff 26 gammaLambda trace + qmulAff 26 correction g)
      envelope ∷ dutchTraceParams gammaLambda correction ps gs)

trueOnlineCorrectedGrad :
  Int -> Int -> List ParamState -> List Int -> List Int
trueOnlineCorrectedGrad _ _ [] _ = []
trueOnlineCorrectedGrad _ _ (_ ∷ _) [] = []
trueOnlineCorrectedGrad scale qDiff (p ∷ ps) (g ∷ gs) =
  withParam p (\ _ trace _ ->
    (qmulAff 26 scale trace - qmulAff 26 qDiff g) ∷
      trueOnlineCorrectedGrad scale qDiff ps gs)

stoSignUpdateList :
  Int -> Int -> Int -> List ParamState -> List Int -> List Int -> List ParamState
stoSignUpdateList _ _ _ [] _ _ = []
stoSignUpdateList _ _ _ (_ ∷ _) [] _ = []
stoSignUpdateList _ _ _ (_ ∷ _) (_ ∷ _) [] = []
stoSignUpdateList beta2 l2Decay learningRate
  (p ∷ ps) (gradient ∷ gradients) (noise ∷ noises) =
  withParam p (\ weight trace oldEnvelope ->
    let envelope = hsMaxInt (qmulAff 26 beta2 oldEnvelope) (absAff gradient)
        direction = gradient + qmulAff 26 envelope noise
        step = qmulAff 26 learningRate (signAff direction)
        decay = qmulAff 26 learningRate (qmulAff 26 l2Decay weight)
        nextWeight = weight - step - decay
    in MkParam nextWeight trace envelope ∷
       stoSignUpdateList beta2 l2Decay learningRate ps gradients noises)

clearDutchTraces : List ParamState -> List ParamState
clearDutchTraces [] = []
clearDutchTraces (p ∷ ps) =
  withParam p (\ weight _ envelope ->
    MkParam weight 0 envelope ∷ clearDutchTraces ps)

optimizerUniformList :
  Int -> Int -> Int -> Int -> Int -> Bool -> Int -> List Int
optimizerUniformList key0 key1 episode stepIndex site anti count =
  go 0 count
  where
    go : Int -> Int -> List Int
    go index remaining =
      if remaining <= 0 then []
      else
        let uniform = philoxFirstQ26
              (philox4Q26 key0 key1 episode stepIndex site index)
            noise = hsSelectInt anti (0 - uniform) uniform
        in noise ∷ go (index + 1) (remaining - 1)

updateTrueOnlineTransition :
  Hyper -> Int -> Int -> Int -> Int -> Int -> Bool ->
  Int -> Int -> Int -> Int -> Int -> List Int ->
  List ParamState -> List ParamState
updateTrueOnlineTransition h key0 key1 episode stepIndex site anti
  reward currentQ previousLogP qOld nextQ nextLogP currentGradient params =
  withHyper h (\ qOne qShift gamma lambda tau alpha learningRate beta2 l2Decay
                  kellyExposureDivisor _ kellyRuinWealthFloor ->
    let alphaTau = qmulAff qShift alpha tau
        previousMunch = qmulAff qShift alphaTau previousLogP
        nextMunch = qmulAff qShift alphaTau nextLogP
        kellyLogReward =
          kellyLogGrowthAff qOne kellyExposureDivisor reward kellyRuinWealthFloor
        delta = kellyLogReward + previousMunch
                  + qmulAff qShift gamma (nextQ - nextMunch) - currentQ
        qDifference = currentQ - qOld
        gammaLambda = qmulAff qShift gamma lambda
        traceDot = sumTraceDot params currentGradient
        correction = qOne - qmulAff qShift
          (qmulAff qShift learningRate gammaLambda) traceDot
        traceNext = dutchTraceParams gammaLambda correction params currentGradient
        corrected = trueOnlineCorrectedGrad
          (delta + qDifference) qDifference traceNext currentGradient
        optimizerNoise = optimizerUniformList key0 key1 episode stepIndex
          (site + 17) anti (listLengthInt params)
    in stoSignUpdateList beta2 l2Decay learningRate
         traceNext corrected optimizerNoise)

{-# COMPILE AGDA2HS updateTrueOnlineTransition #-}

minGruQActionCount : List ParamState -> Int
minGruQActionCount params = hsMaxInt 1 (paramPairCount params - 5)

uniformForPolicy : Int -> Int -> Int -> Int -> Int -> Bool -> Int
uniformForPolicy key0 key1 episode stepIndex site anti =
  let raw = philoxFirstQ26
        (philox4Q26 key0 key1 episode stepIndex (site + 99) 0)
      positive = hsSelectInt (raw < 0) (raw + 67108864) raw
  in hsSelectInt anti (67108863 - positive) positive

stepModelRaw :
  Hyper -> Model ->
  Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
  Bool -> Bool -> Model
stepModelRaw h model key0 key1 episode stepIndex noiseSite
  x0 x1 reward terminal anti =
  withModel model (\ params history previousLogP qOld pending previousAction ->
    withHyper h (\ qOne qShift _ _ tau _ _ _ _ _ _ _ ->
      if terminal then
        (let currentQ =
               if pending
                 then minGruSequenceQValue qOne qShift params history previousAction
                 else 0
             currentGradient =
               if pending
                 then minGruSequenceCotangents qOne qShift params history previousAction
                 else listZerosInt (listLengthInt params)
             paramsUpdated =
               if pending
                 then updateTrueOnlineTransition h key0 key1 episode stepIndex
                        noiseSite anti reward currentQ previousLogP qOld 0 0
                        currentGradient params
                 else params
         in MkModel (clearDutchTraces paramsUpdated) [] 0 0 False 0)
      else
        (let actionCount = minGruQActionCount params
             noiseVector =
               modelNoiseVectorQ26 key0 key1 episode stepIndex noiseSite
                 actionCount anti
             frame = MkMinGruFrame x0 x1 noiseVector
             historyNow = appendList history (frame ∷ [])
             scores =
               minGruSequenceQValues qOne qShift params historyNow 0 actionCount
             scaledScores = scaleSparseScores tau scores
             probabilities = sparsemaxProbsAff qOne scaledScores
             uniform =
               uniformForPolicy key0 key1 episode stepIndex noiseSite anti
             sampled = sampleSparsemaxAff qOne uniform scores probabilities
         in withSparseAction sampled (λ action score probability →
              let qLogPi = sparsemaxQLogDualZeroAff qOne probability
                  previousCurrentQ =
                    if pending
                      then minGruSequenceQValue qOne qShift params history previousAction
                      else 0
                  previousGradient =
                    if pending
                      then minGruSequenceCotangents qOne qShift params history previousAction
                      else listZerosInt (listLengthInt params)
                  paramsNext =
                    if pending
                      then updateTrueOnlineTransition h key0 key1 episode stepIndex
                             noiseSite anti reward previousCurrentQ previousLogP qOld
                             score qLogPi previousGradient params
                      else params
              in MkModel paramsNext historyNow qLogPi
                   (if pending then score else 0) True action))))

{-# COMPILE AGDA2HS stepModelRaw #-}

stepModelConnected :
  (@0 semantics : CanonicalLearnerSemantics) ->
  Hyper ->
  Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
  Bool -> Bool -> Model -> Model
stepModelConnected _ h key0 key1 episode stepIndex noiseSite
  x0 x1 reward terminal anti model =
  stepModelRaw h model key0 key1 episode stepIndex noiseSite
    x0 x1 reward terminal anti

stepModelConnectedCRN :
  (@0 semantics : CanonicalLearnerSemantics) ->
  Hyper ->
  Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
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
      ∷ quote philox4Q26
      ∷ quote Word64
      ∷ quote int64
      ∷ quote primWord64FromNat
      ∷ quote primWord64ToNat
      ∷ quote philox4x32Ten
      ∷ quote philoxWordsToInt
      ∷ quote philoxWord32ToInt
      ∷ quote intToWord32
      ∷ quote unsafeIntToNat
      ∷ quote intToWord
      ∷ quote philox4x32Core
      ∷ quote philoxRounds32
      ∷ quote philoxRound32
      ∷ quote philoxMulHiLo32
      ∷ quote xorWord32
      ∷ quote xorBits32
      ∷ quote xorBit32
      ∷ quote word32Drop
      ∷ quote word32
      ∷ quote word32Bits
      ∷ quote word32Odd
      ∷ quote word32Half
      ∷ quote centeredWordQ26
      ∷ quote centerPhilox4Q26
      ∷ quote philoxFirstQ26
      ∷ quote philoxSecondQ26
      ∷ quote philoxSum4Q26
      ∷ quote normalMarsagliaPolarQ26
      ∷ quote normalMarsagliaPolarPairQ26
      ∷ quote normalPolarAttemptQ26
      ∷ quote sqrtQ26Aff
      ∷ quote sqrtUnitPwlQ26
      ∷ quote signedSqrtNormalQ26
      ∷ quote factorizedNoisePairQ26
      ∷ quote factorizedBiasNoiseQ26
      ∷ quote actionNoiseListQ26
      ∷ quote modelNoiseVectorQ26
      ∷ quote optimizerNoiseListQ26
      ∷ quote qmulAff
      ∷ quote qdivAff
      ∷ quote intDivAff
      ∷ quote sqrtNewton
      ∷ quote integerSqrtAff
      ∷ quote invSqrtQ26
      ∷ quote qShiftOf
      ∷ quote lnTwoFixed
      ∷ quote expNegAff
      ∷ quote absAff
      ∷ quote signAff
      ∷ quote minIntAff
      ∷ quote maxIntAff
      ∷ quote appendList
      ∷ quote listLengthInt
      ∷ quote listZerosInt
      ∷ quote listSumInt
      ∷ quote listAtInt
      ∷ quote sigmoidAff
      ∷ quote sigmoidSlopeAff
      ∷ quote pufferCandidateAff
      ∷ quote polyEvalFixed
      ∷ quote sparsemaxQLogDualZeroAff
      ∷ quote qlogUnitAff
      ∷ quote kellyExposureQ26
      ∷ quote kellyGrossWealthQ26
      ∷ quote kellyReturnAdmissibleQ26
      ∷ quote kellyLogGrowthAff
      ∷ quote cotIndexOfInt
      ∷ quote cotTape
      ∷ quote cotZeros
      ∷ quote cotangentAccumulate
      ∷ quote cotangentWorklist
      ∷ quote iterativeCotangents
      ∷ quote cotIndexAtParam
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
      ∷ quote sortDescInt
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
      ∷ quote scaleSparseScores
      ∷ quote initialParamStates
      ∷ quote natLeBool
      ∷ quote natEq
      ∷ quote natToInt
      ∷ quote listLengthNat
      ∷ quote divMod20
      ∷ quote SparseMask
      ∷ quote SparseMaskResult
      ∷ quote sparseMaskBits
      ∷ quote sparseMaskDropResult
      ∷ quote sparseMaskKeepResult
      ∷ quote sparseMaskKeepNext
      ∷ quote sparseMaskBuild
      ∷ quote SparseNetworkMask
      ∷ quote SparseNetworkMaskResult
      ∷ quote sparseNetworkMaskCombine
      ∷ quote sparseNetworkMaskBuild
      ∷ quote appendMaskBits
      ∷ quote sparseNetworkWeightBits
      ∷ quote sparseActionParameterMask
      ∷ quote sparseNetworkParameterBits
      ∷ quote applySparseMask
      ∷ quote lecunSqrtThreeQ26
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
      ∷ quote trueOnlineCorrectedGrad
      ∷ quote stoSignUpdateList
      ∷ quote clearDutchTraces
      ∷ quote updateTrueOnlineTransition
      ∷ quote minGruQActionCount
      ∷ quote uniformForPolicy
      ∷ quote minGruApplyStep
      ∷ quote minGruApplySteps
      ∷ quote appendMinGruSteps
      ∷ quote qOne
      ∷ quote qShift
      ∷ quote Hyper
      ∷ quote ParamState
      ∷ quote Model
      ∷ quote MinGruFrame
      ∷ quote MinGruStep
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
      ∷ quote Int
      ∷ quote Bool
      ∷ quote Nat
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
      ∷ quote _∷_
      ∷ quote _,_
      ∷ quote MkHyper
      ∷ quote MkParam
      ∷ quote MkModel
      ∷ quote MkMinGruFrame
      ∷ quote MkMinGruStep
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
      ∷ quote sparseInitNonIntegralBudget
      ∷ quote sparseInitTooFewRetained
      ∷ quote sparseInitMaskUnavailable
      ∷ quote CotIndexZero
      ∷ quote CotIndexSuc
      ∷ quote CotConst
      ∷ quote CotVar
      ∷ quote CotAdd
      ∷ quote CotNeg
      ∷ quote CotQmul
      ∷ quote CotSigmoid
      ∷ quote CotPufferCandidate
      ∷ quote TapeConst
      ∷ quote TapeVar
      ∷ quote TapeAdd
      ∷ quote TapeNeg
      ∷ quote TapeQmul
      ∷ quote TapeSigmoid
      ∷ quote TapePufferCandidate
      ∷ quote CotFuelZero
      ∷ quote CotFuelSuc
      ∷ quote MkCotTapeResult
      ∷ quote withCotTapeResult
      ∷ quote withPair
      ∷ quote split2
      ∷ quote dupInt
      ∷ quote hsShiftR
      ∷ quote hsShiftL
      ∷ quote hsCountLeadingZeros
      ∷ quote hsBangApp
      ∷ quote hsSeq
      ∷ quote hsSelectInt
      ∷ quote hsAbsInt
      ∷ quote hsMaxInt
      ∷ quote libdivideS64BranchfreeGen
      ∷ quote libdivideS64BranchfreeDo
      ∷ quote Haskell.Prelude.Num._+_
      ∷ quote Haskell.Prelude.Num._-_
      ∷ quote Haskell.Prelude.Num._*_
      ∷ quote Agda.Builtin.Word.primWord64FromNat
      ∷ quote Agda.Builtin.Word.primWord64ToNat
      ∷ quote Haskell.Prelude.Eq._==_
      ∷ quote Haskell.Prelude.Ord._<_
      ∷ quote Haskell.Prelude.Ord._<=_
      ∷ quote Agda.Builtin.Word.primWord64FromNat
      ∷ quote Agda.Builtin.Word.primWord64ToNat
      ∷ quote Haskell.Prelude.iNumInt
      ∷ quote Haskell.Prelude.iNumberInt
      ∷ quote Haskell.Prelude.iEqInt
      ∷ quote Haskell.Prelude.iOrdInt
      ∷ quote Agda.Primitive.lzero
      ∷ quote Agda.Primitive.lsuc
      ∷ quote Agda.Primitive._⊔_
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
      ∷ quote cotParamValue
      ∷ quote paramWeights
      ∷ quote cotTape
      ∷ quote cotFuelAdd
      ∷ quote withCotTapeResult
      ∷ quote cotZeros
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
      ∷ quote CotQmul
      ∷ quote CotSigmoid
      ∷ quote CotPufferCandidate
      ∷ quote TapeConst
      ∷ quote TapeVar
      ∷ quote TapeAdd
      ∷ quote TapeNeg
      ∷ quote TapeQmul
      ∷ quote TapeSigmoid
      ∷ quote TapePufferCandidate
      ∷ quote CotFuelZero
      ∷ quote CotFuelSuc
      ∷ quote MkCotTapeResult
      ∷ quote qmulAff
      ∷ quote qdivAff
      ∷ quote sigmoidAff
      ∷ quote expNegAff
      ∷ quote pufferCandidateAff
      ∷ quote polyEvalFixed
      ∷ quote listAtInt
      ∷ quote listLengthInt
      ∷ quote split2
      ∷ quote withPair
      ∷ quote dupInt
      ∷ quote hsShiftR
      ∷ quote Haskell.Prelude.Num._+_
      ∷ quote Haskell.Prelude.Num._-_
      ∷ quote Haskell.Prelude.Num._*_
      ∷ quote Int
      ∷ quote List
      ∷ quote _×_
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
      ∷ []
  ; trustedPrimitives =
      quote Haskell.Prelude.Num._+_
      ∷ quote Haskell.Prelude.Num._-_
      ∷ quote Haskell.Prelude.Num._*_
      ∷ quote Haskell.Prelude.Eq._==_
      ∷ quote Haskell.Prelude.Ord._<_
      ∷ quote Haskell.Prelude.Ord._<=_
      ∷ []
  ; trustedTypes =
      quote Int
      ∷ quote Word64
      ∷ quote Bool
      ∷ quote Nat
      ∷ quote List
      ∷ quote _×_
      ∷ quote Agda.Primitive.Level
      ∷ []
  ; runtimeDataTypes =
      quote Int
      ∷ quote Word64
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
      ∷ quote Model
      ∷ quote MinGruFrame
      ∷ quote MinGruStep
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
      ∷ quote int64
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
      ∷ quote MkModel
      ∷ quote MkMinGruFrame
      ∷ quote MkMinGruStep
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
      ∷ quote sparseInitNonIntegralBudget
      ∷ quote sparseInitTooFewRetained
      ∷ quote sparseInitMaskUnavailable
      ∷ quote CotIndexZero
      ∷ quote CotIndexSuc
      ∷ quote CotConst
      ∷ quote CotVar
      ∷ quote CotAdd
      ∷ quote CotNeg
      ∷ quote CotQmul
      ∷ quote CotSigmoid
      ∷ quote CotPufferCandidate
      ∷ quote TapeConst
      ∷ quote TapeVar
      ∷ quote TapeAdd
      ∷ quote TapeNeg
      ∷ quote TapeQmul
      ∷ quote TapeSigmoid
      ∷ quote TapePufferCandidate
      ∷ quote CotFuelZero
      ∷ quote CotFuelSuc
      ∷ quote MkCotTapeResult
      ∷ []
  ; trustedInstances =
      quote Haskell.Prelude.iNumNat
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
    auditNatEq (countName raw refs) zero && allCopyRefsZero policies refs

  allOtherCopyRefsZero : Name -> List (Name × Name) -> List Name -> Bool
  allOtherCopyRefsZero _ [] _ = True
  allOtherCopyRefsZero expected ((boundary , raw) ∷ policies) refs =
    (primQNameEquality expected raw || auditNatEq (countName raw refs) zero) &&
    allOtherCopyRefsZero expected policies refs

  checkDupPolicy : Name -> List Name -> Bool
  checkDupPolicy owner refs = checkCopyPolicy owner refs (copyPolicy learnerBendManifest)
    where
      checkCopyPolicy : Name -> List Name -> List (Name × Name) -> Bool
      checkCopyPolicy owner refs [] = allCopyRefsZero (copyPolicy learnerBendManifest) refs
      checkCopyPolicy owner refs ((boundary , raw) ∷ policies)
        with primQNameEquality owner boundary
      ... | True =
        auditNatEq (countName raw refs) (suc zero) &&
        allOtherCopyRefsZero raw (copyPolicy learnerBendManifest) refs
      ... | False =
        auditNatEq (countName raw refs) zero &&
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
