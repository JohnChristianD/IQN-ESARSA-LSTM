{-# LANGUAGE NoImplicitPrelude #-}
module Main where

import qualified Prelude as P
import qualified CanonicalLearnerMonolith as Learner

qOne :: P.Int
qOne = 67108864

checkQ26 :: P.String -> P.Int -> P.Double -> P.Double -> P.IO ()
checkQ26 label actual expected tolerance =
  if P.abs (P.fromIntegral actual - expected) <= tolerance
    then P.pure ()
    else P.error label

main :: P.IO ()
main = do
  -- Exercise mantissas near the upper end of [1, 2), where the old t^5
  -- atanh truncation had its largest error.
  P.mapM_
    (\p ->
      checkQ26
        "qlogUnitAff exceeds 20 Q26 units"
        (Learner.qlogUnitAff qOne p 1)
        (P.log (P.fromIntegral p P./ P.fromIntegral qOne) P.* P.fromIntegral qOne)
        20)
    [ P.div (qOne P.* 5) 4
    , P.div (qOne P.* 3) 2
    , P.div (qOne P.* 7) 4
    , P.div (qOne P.* 199) 100
    , P.div (qOne P.* 5) 2
    , qOne P.* 3
    ]

  -- Keep the existing integer exp/sigmoid kernels covered by an independent
  -- Double oracle in tests only; production remains signed Q26 Int arithmetic.
  P.mapM_
    (\i ->
      let magnitude = P.div (qOne P.* i) 32
      in checkQ26
           "expNegCephesAff exceeds 128 Q26 units"
           (Learner.expNegCephesAff qOne magnitude)
           (P.exp (P.negate (P.fromIntegral magnitude P./ P.fromIntegral qOne))
             P.* P.fromIntegral qOne)
           128)
    [0 .. 256]

  P.mapM_
    (\i ->
      let x = P.div (qOne P.* i) 16
          expected = 1 P./ (1 P.+ P.exp (P.negate (P.fromIntegral x P./ P.fromIntegral qOne)))
      in checkQ26
           "sigmoidCephesAff exceeds 128 Q26 units"
           (Learner.sigmoidCephesAff qOne x)
           (expected P.* P.fromIntegral qOne)
           128)
    [-128 .. 128]
