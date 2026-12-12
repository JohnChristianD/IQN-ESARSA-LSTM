module Main where

import qualified CanonicalLearnerMonolith as Learner

assertEqual :: (Eq a, Show a) => String -> a -> a -> IO ()
assertEqual label actual expected
  | actual == expected = pure ()
  | otherwise = error
      (label ++ ": expected " ++ show expected ++ ", received " ++ show actual)

main :: IO ()
main = do
  assertEqual
    "Philox4x32-10 zero counter/key"
    (Learner.philox4x32Core 0 0 0 0 0 0)
    (0x6627e8d5, (0xe169c58d, (0xbc57ac4c, 0x9b00dbd8)))

  assertEqual
    "Philox4x32-10 all-ones counter/key"
    (Learner.philox4x32Core 0xffffffff 0xffffffff 0xffffffff 0xffffffff 0xffffffff 0xffffffff)
    (0x408f276d, (0x41c83b0e, (0xa20bc7c6, 0x6d5451fd)))

  assertEqual
    "Philox4x32-10 pi-digit counter/key"
    (Learner.philox4x32Core
      0xa4093822 0x299f31d0
      0x243f6a88 0x85a308d3 0x13198a2e 0x03707344)
    (0xd16cfe09, (0x94fdcceb, (0x5001e420, 0x24126ea1)))


  assertEqual
    "Philox4x32-10 counter variation"
    (Learner.philox4x32Core 0 0 1 0 0 0)
    (0xf8e4cca4, (0x5cb200db, (0xb1a574eb, 0x097eff67)))

  assertEqual
    "Philox4x32-10 key variation"
    (Learner.philox4x32Core 1 0 0 0 0 0)
    (0xe3e80670, (0xe50a0ebc, (0x95f222c0, 0xb615aa27)))

  assertEqual
    "optimizer update leaves unused lazy noise tail unforced"
    (map Learner.pWeight
      (Learner.stoSignUpdateStream
        0.5 0.0 0.1
        [Learner.MkParam 1.0 0.0 0.0]
        [1.0]
        (Learner.NoiseCons 0.25
          (error "unused optimizer noise tail was forced"))))
    [0.9]

  assertEqual
    "lazy optimizer stream preserves ascending Philox block order"
    (map Learner.pWeight
      (Learner.stoSignUpdateStream
        1.0 0.0 0.1
        [ Learner.MkParam 1.0 0.0 1.0
        , Learner.MkParam 1.0 0.0 1.0
        , Learner.MkParam 1.0 0.0 1.0
        ]
        [0.0, 0.0, 0.0]
        (Learner.optimizerNoiseStream 0 0 0 0 0 False 3)))
    [1.1, 1.1, 0.9]

  putStrLn "Philox4x32-10 and lazy optimizer-noise tests passed."
