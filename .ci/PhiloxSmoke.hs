{-# LANGUAGE NoImplicitPrelude #-}
module Main where

import qualified Prelude as P
import qualified CanonicalLearnerMonolith as Learner

main :: P.IO ()
main =
  case Learner.philox4x32Ten 0 0 0 0 0 0 of
    (a, (b, (c, d))) ->
      if (a, b, c, d) ==
           (1713891541, 3781805453, 3159862348, 2600524760)
        then P.pure ()
        else P.error "Philox4x32-10 zero-key/zero-counter vector mismatch"
