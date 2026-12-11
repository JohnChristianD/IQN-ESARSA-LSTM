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
  -- Exercise mantissas near the upper end of [1, 2), where the atanh
  -- parameter is largest and fixed-point truncation is most demanding.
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
           "expNegAff exceeds 128 Q26 units"
           (Learner.expNegAff qOne magnitude)
           (P.exp (P.negate (P.fromIntegral magnitude P./ P.fromIntegral qOne))
             P.* P.fromIntegral qOne)
           128)
    [0 .. 256]

  P.mapM_
    (\i ->
      let x = P.div (qOne P.* i) 16
          expected = 1 P./ (1 P.+ P.exp (P.negate (P.fromIntegral x P./ P.fromIntegral qOne)))
      in checkQ26
           "sigmoidAff exceeds 128 Q26 units"
           (Learner.sigmoidAff qOne x)
           (expected P.* P.fromIntegral qOne)
           128)
    [-128 .. 128]

  -- Kelly utility is log gross-wealth growth, not a robust loss of TD error.
  -- champHyper uses an exposure divisor of two, hence f = 1/2.
  let exposureDivisor = qOne * 2
      returns =
        [ P.negate (P.div (qOne * 3) 2)
        , P.negate qOne
        , P.negate (P.div qOne 2)
        , 0
        , P.div qOne 2
        , qOne
        , qOne * 2
        ]
  if Learner.kellyReturnAdmissibleQ26 qOne exposureDivisor (P.negate (P.div (qOne * 3) 2))
    then P.pure ()
    else P.error "Kelly admissibility rejected positive gross wealth"
  if Learner.kellyReturnAdmissibleQ26 qOne exposureDivisor (P.negate (qOne * 2))
    then P.error "Kelly admissibility accepted zero gross wealth"
    else P.pure ()
  P.mapM_
    (\r ->
      checkQ26
        "kellyLogGrowthAff differs from log(1 + f*R)"
        (Learner.kellyLogGrowthAff qOne exposureDivisor r 67)
        (P.log (1 P.+ P.fromIntegral r P./ (2 P.* P.fromIntegral qOne))
          P.* P.fromIntegral qOne)
        40)
    returns
  -- Positive wealth remains unclipped even below the ruin sentinel.
  let nearRuinPositiveReturn = P.negate (qOne * 2) P.+ 4
  if Learner.kellyReturnAdmissibleQ26 qOne exposureDivisor nearRuinPositiveReturn
    then P.pure ()
    else P.error "Kelly admissibility rejected the smallest tested positive wealth"
  checkQ26
    "Kelly utility clipped strictly positive gross wealth"
    (Learner.kellyLogGrowthAff qOne exposureDivisor nearRuinPositiveReturn 67)
    (P.log (2 P./ P.fromIntegral qOne) P.* P.fromIntegral qOne)
    20

  checkQ26
    "Kelly ruin floor differs from log epsilon"
    (Learner.kellyLogGrowthAff qOne exposureDivisor (P.negate (qOne * 2)) 67)
    (P.log (67 P./ P.fromIntegral qOne) P.* P.fromIntegral qOne)
    20

  -- The scalar transcendental helpers are also checked at Q8.24, independently
  -- of the learner's current Q26 record/default configuration.
  let qOne24 = 16777216
  P.mapM_
    (\\i ->
      let magnitude = P.div (qOne24 * i) 32
      in checkQ26
           "Q8.24 expNegAff exceeds 128 fixed-point units"
           (Learner.expNegAff qOne24 magnitude)
           (P.exp (P.negate (P.fromIntegral magnitude P./ P.fromIntegral qOne24))
             P.* P.fromIntegral qOne24)
           128)
    [0 .. 256]

  P.mapM_
    (\\i ->
      let x = P.div (qOne24 * i) 16
          expected = 1 P./ (1 P.+ P.exp (P.negate (P.fromIntegral x P./ P.fromIntegral qOne24)))
      in checkQ26
           "Q8.24 sigmoidAff exceeds 128 fixed-point units"
           (Learner.sigmoidAff qOne24 x)
           (expected P.* P.fromIntegral qOne24)
           128)
    [-128 .. 128]

  P.mapM_
    (\\p ->
      checkQ26
        "Q8.24 qlogUnitAff exceeds 40 fixed-point units"
        (Learner.qlogUnitAff qOne24 p 1)
        (P.log (P.fromIntegral p P./ P.fromIntegral qOne24) P.* P.fromIntegral qOne24)
        40)
    [ P.div (qOne24 * 5) 4
    , P.div (qOne24 * 3) 2
    , P.div (qOne24 * 7) 4
    , P.div (qOne24 * 199) 100
    , P.div (qOne24 * 5) 2
    , qOne24 * 3
    ]
  -- Fixed-key Marsaglia polar samples should have approximately zero mean
  -- and unit variance. The stream is deterministic, not a flaky RNG test.
  let normals =
        P.map
          (Learner.normalMarsagliaPolarQ26 qOne 123 456 7 9 11)
          [0 .. 2047]
      scaled = P.map (\x -> P.fromIntegral x P./ P.fromIntegral qOne) normals
      sampleMean = P.sum scaled P./ 2048
      sampleVariance =
        P.sum (P.map (\x -> x P.* x) scaled) P./ 2048
          P.- sampleMean P.* sampleMean
  if P.abs sampleMean < 0.2 P.&& sampleVariance > 0.65 P.&& sampleVariance < 1.35
    then P.pure ()
    else P.error "Marsaglia polar fixed-stream moments outside tolerance"
