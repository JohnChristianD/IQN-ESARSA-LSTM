module Main where

import qualified Prelude as P
import qualified CanonicalLearnerMonolith as Learner

checkClose :: P.String -> P.Double -> P.Double -> P.Double -> P.IO ()
checkClose label actual expected tolerance =
  if P.abs (actual P.- expected) P.<= tolerance
    then P.pure ()
    else P.error label

main :: P.IO ()
main = do
  P.mapM_
    (\x ->
      let expected = 1 P./ (1 P.+ P.exp (P.negate x))
      in checkClose
           "sigmoidAff differs from native Double sigmoid"
           (Learner.sigmoidAff x) expected 1.0e-14)
    [-32.0, -20.0, -8.0, -4.0, -1.0, 0.0, 1.0, 4.0, 8.0, 20.0, 32.0]

  -- StoSignSGD is a descent update. Verify its input is the negative
  -- True-Online SARSA ascent increment.
  case Learner.trueOnlineLossGradient
         2.0 1.0 [Learner.MkParam 0.0 0.5 0.0] [3.0] of
    [gradient] ->
      checkClose "True-Online descent gradient has wrong sign"
        gradient 2.0 1.0e-14
    _ -> P.error "True-Online gradient length mismatch"

  -- Canonical full-Kelly log growth: reward = log(1 + R), loss = its negative.
  let returns = [-0.99, -0.9, -0.5, 0.0, 0.5, 1.0, 2.0]
  P.mapM_
    (\r ->
      let expected = P.log (1.0 P.+ r)
      in do
        checkClose
          "kellyLogGrowth differs from log(1 + R)"
          (Learner.kellyLogGrowth r) expected 1.0e-14
        checkClose
          "kellyLogGrowthLoss is not negative Kelly reward"
          (Learner.kellyLogGrowthLoss r) (P.negate expected) 1.0e-14)
    returns

  if Learner.kellyFraction P.== 1.0
    then P.pure ()
    else P.error "Kelly fraction is not full Kelly"
  if Learner.kellyReturnAdmissible (-1.0)
    then P.error "Kelly admissibility accepted zero gross wealth"
    else P.pure ()
  if Learner.kellyReturnAdmissible (-1.0 P.+ 1.0e-12)
    then P.pure ()
    else P.error "Kelly admissibility rejected positive gross wealth"

  let normals =
        P.map
          (Learner.normalMarsagliaPolar 123 456 7 9 11)
          [0 .. 4095]
      sampleMean = P.sum normals P./ 4096.0
      sampleVariance =
        P.sum (P.map (\x -> x P.* x) normals) P./ 4096.0
          P.- sampleMean P.* sampleMean
  if P.abs sampleMean P.< 0.12
       P.&& sampleVariance P.> 0.8
       P.&& sampleVariance P.< 1.2
    then P.pure ()
    else P.error "Marsaglia polar fixed-stream moments outside tolerance"
