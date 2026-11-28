import MillerSharp.Applications

-- Executable checks of the extremal input and the integer cutoff.
#guard MillerGrh.sppBool 9 1
#guard !MillerGrh.sppBool 9 2
#guard Sharp.millerTest 3
#guard Sharp.millerTest 97
#guard !Sharp.millerTest 9
#guard !Sharp.millerTest 561
#guard !Sharp.millerTest 2047
#guard Sharp.bitBound 16 == 87
#guard Sharp.bitBound (2^80) < 2^80 - 1
