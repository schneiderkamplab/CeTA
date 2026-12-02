-- Shared process protocol only; mathematical acceptance stays in the checkers.
module Ceta.Input.Result (certified, rejected, unsupported, usageError) where
import System.Exit (ExitCode(..), exitWith)
import System.IO (hPutStrLn, stderr)

emit :: String -> Int -> String -> IO a
emit verdict code message = do
  putStrLn verdict
  if null message then pure () else hPutStrLn stderr message
  exitWith (if code == 0 then ExitSuccess else ExitFailure code)

certified :: IO a
certified = emit "CERTIFIED" 0 ""
rejected, unsupported, usageError :: String -> IO a
rejected = emit "REJECTED" 1
unsupported = emit "UNSUPPORTED" 2
usageError = emit "ERROR" 4
