{-# OPTIONS
--rewriting
--confluence-check
--no-eta-equality
--erased-funext
--erased-quotients
--erased-propext
--prop
--no-positivity-check
--sized-types
#-}

module CanonicalLearnerTheorems where

open import CanonicalLearnerMonolith public

-- --type-in-type should never be banned since it's a good debugging hunting technique according to ncatlab.com/Agda Cockx's Github entry
