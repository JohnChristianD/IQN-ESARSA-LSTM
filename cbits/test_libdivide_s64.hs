module Main where

import CanonicalLearnerMonolith (divLibdivideS64Aff)

main :: IO ()
main =
  if and
       [ divLibdivideS64Aff 10 3 == 3
       , divLibdivideS64Aff (-10) 3 == -3
       , divLibdivideS64Aff 10 (-3) == -3
       , divLibdivideS64Aff (-10) (-3) == 3
       , divLibdivideS64Aff 17 4 == 4
       ]
    then putStrLn "Agda2HS libdivide FFI tests passed"
    else fail "Agda2HS libdivide FFI test failed"
