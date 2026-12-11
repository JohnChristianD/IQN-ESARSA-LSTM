{-# LANGUAGE NoImplicitPrelude #-}

module Main (main) where

import qualified Prelude as P
import qualified CanonicalLearnerMonolith as L

assert :: P.String -> P.Bool -> P.IO ()
assert label condition =
  if condition then P.pure () else P.error ("FAILED: " P.++ label)

assertEqual :: (P.Eq a, P.Show a) => P.String -> a -> a -> P.IO ()
assertEqual label expected actual =
  if actual P.== expected
    then P.pure ()
    else P.error
      (label P.++ ": expected " P.++ P.show expected
        P.++ ", got " P.++ P.show actual)

assertNear :: P.String -> P.Double -> P.Double -> P.IO ()
assertNear label expected actual =
  assert label (P.abs (expected P.- actual) P.<= 1.0e-12)

main :: P.IO ()
main = do
  assertEqual "Philox4x32-10 zero vector"
    (1713891541, (3781805453, (3159862348, 2600524760)))
    (L.philox4x32Ten 0 0 0 0 0 0)

  assertEqual "Philox4x32-10 all-ones vector"
    (1083123565, (1103641358, (2718681030, 1834242557)))
    (L.philox4x32Ten 4294967295 4294967295
      4294967295 4294967295 4294967295 4294967295)

  assertEqual "sparsemax puts all mass on strict maximum"
    [1.0, 0.0, 0.0]
    (L.sparsemaxProbsAff [3.0, 1.0, 0.0])

  assertEqual "Kelly rejects zero gross wealth"
    P.False (L.kellyReturnAdmissible (-1.0))
  assertEqual "Kelly accepts positive gross wealth"
    P.True (L.kellyReturnAdmissible (-0.5))
  assertNear "Kelly log-growth"
    (P.log 0.5) (L.kellyLogGrowth (-0.5))
  assertNear "Kelly loss is negative log-growth"
    (P.negate (P.log 0.5)) (L.kellyLogGrowthLoss (-0.5))

  let normalA = L.normalMarsagliaPolar 0 0 0 0 0 0
      normalB = L.normalMarsagliaPolar 0 0 0 0 0 0
  assertEqual "counter-addressed normal is deterministic" normalA normalB
  assert "counter-addressed normal is finite"
    (P.not (P.isNaN normalA) P.&& P.not (P.isInfinite normalA))

  assertEqual "True-Online ascent increment is negated for descent"
    [-7.0]
    (L.trueOnlineLossGradient 3.0 2.0
      [L.MkParam 0.0 5.0 0.0] [4.0])

  P.putStrLn "Agda2HS extracted runtime regressions passed."
