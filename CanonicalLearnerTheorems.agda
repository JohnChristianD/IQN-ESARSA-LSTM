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
--no-termination-check
--no-positivity-check
--sized-types
#-}

module CanonicalLearnerTheorems where

open import CanonicalLearnerMonolith public

-- --type-in-type should never be banned since it's a good debugging hunting technique according to ncatlab.com/Agda Cockx's Github entry
