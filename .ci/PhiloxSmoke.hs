{-# LANGUAGE NoImplicitPrelude #-}
module Main where

import qualified Prelude as P
import qualified CanonicalLearnerMonolith as Learner

check
  :: P.String
  -> (P.Int, (P.Int, (P.Int, P.Int)))
  -> (P.Int, (P.Int, (P.Int, P.Int)))
  -> P.IO ()
check label actual expected =
  if actual P.== expected
    then P.pure ()
    else P.error label

main :: P.IO ()
main = do
  check "Philox4x32-10 zero-key/zero-counter vector mismatch"
    (Learner.philox4x32Ten 0 0 0 0 0 0)
    (1713891541, (3781805453, (3159862348, 2600524760)))
  check "Philox4x32-10 Hackage nonzero reference vector mismatch"
    (Learner.philox4x32Ten 123 456 1542672372 2566503131 1333882027 3861633077)
    (29730970, (3363320613, (1875631942, 241052680)))
