module Main where

import qualified CanonicalLearnerMonolith as Learner

assertEqual :: (Eq a, Show a) => String -> a -> a -> IO ()
assertEqual label actual expected
  | actual == expected = pure ()
  | otherwise = error
      (label ++ ": expected " ++ show expected ++ ", received " ++ show actual)

main :: IO ()
main = do
  let shape = Learner.MkNetworkShape 3 2 2 4
  assertEqual "D=3,H=2,L=2,A=4 matrix weight count"
    (Learner.networkWeightCount shape) 38

  case Learner.initModel shape Learner.champHyper 123 of
    Learner.SparseInitReady model -> do
      case Learner.stepModelRaw Learner.champHyper model
        7 11 0 0 0 [0.25, -0.5, 0.75] 0.1 False False of
        Learner.ModelStepReady afterFirst -> do
          assertEqual "first action is in configured range"
            (Learner.modelAction afterFirst < 4) True
          case Learner.stepModelRaw Learner.champHyper afterFirst
            7 11 0 1 0 [-0.75, 0.5, 0.125] 0.2 False False of
            Learner.ModelStepReady afterSecond ->
              assertEqual "second action is in configured range"
                (Learner.modelAction afterSecond < 4) True
            Learner.ModelStepObservationSizeMismatch expected actual ->
              error ("second frame size mismatch: " ++ show expected ++ "/" ++ show actual)
        Learner.ModelStepObservationSizeMismatch expected actual ->
          error ("first frame size mismatch: " ++ show expected ++ "/" ++ show actual)

      case Learner.stepModelRaw Learner.champHyper model
        7 11 0 0 0 [0.0] 0.1 False False of
        Learner.ModelStepObservationSizeMismatch expected actual -> do
          assertEqual "reported expected observation width" expected 3
          assertEqual "reported actual observation width" actual 1
        Learner.ModelStepReady _ ->
          error "wrong-width observation was accepted"

    Learner.SparseInitInvalidShape ->
      error "positive network shape was rejected"
    Learner.SparseInitMaskUnavailable total retained ->
      error ("SparseInit mask unavailable: " ++ show total ++ "/" ++ show retained)

  putStrLn "dimension-generic layered MinGRU tests passed."
