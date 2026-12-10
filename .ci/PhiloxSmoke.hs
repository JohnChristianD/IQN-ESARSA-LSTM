{-# LANGUAGE NoImplicitPrelude #-}
module Main where

import qualified Prelude as P
import qualified CanonicalLearnerMonolith as Learner

main :: P.IO ()
main = do
  case Learner.philox4x32Ten 0 0 0 0 0 0 of
    (a, (b, (c, d))) ->
      if (a, b, c, d) ==
           (1713891541, 3781805453, 3159862348, 2600524760)
        then P.pure ()
        else P.error "Philox4x32-10 zero-key/zero-counter vector mismatch"
  case Learner.philox4x32Ten 123 456 1542672372 2566503131 1333882027 3861633077 of
    (a, (b, (c, d))) ->
      if (a, b, c, d) ==
           (29730970, 3363320613, 1875631942, 241052680)
        then P.pure ()
        else P.error "Philox4x32-10 Hackage nonzero reference vector mismatch"
