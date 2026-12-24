import Goldbach.Basic
import Goldbach.Bits

/-!
# Machine-checked finite verifications

| theorem          | bound  | algorithm                    | trusted                       |
|------------------|--------|------------------------------|-------------------------------|
| `upTo_naive`     | 2000   | trial division (`check`)     | Lean kernel                   |
| `upTo_kernel`    | 10^6   | bit-parallel (`checkBits`)   | Lean kernel (GMP `Nat` ops)   |
| `upTo_native`    | 10^7   | bit-parallel (`checkBits`)   | kernel + compiler/interpreter |

`decide +kernel` makes the kernel evaluate the check, trusting nothing
beyond the kernel. `native_decide` evaluates it with compiled code and adds an
axiom saying so (`…native_decide.ax…`); `#print axioms` below shows it.

The kernel bound stops near 10^6 because the kernel keeps every intermediate
big number it computes (about 3 GB at 10^6), not because of the algorithm.

None of this says anything above its bound. The far larger bounds in
`runs/ledger.json` come from the C program, which is **not** formally
verified; they are computational evidence only. And `Conjecture` itself is
not proved anywhere: it is an open problem.
-/

namespace Goldbach

theorem upTo_naive : UpTo 2000 := check_sound 2000 (by decide +kernel)

theorem upTo_kernel : UpTo 1000000 := checkBits_sound 1000000 600 (by decide +kernel)

theorem upTo_native : UpTo 10000000 := checkBits_sound 10000000 1000 (by native_decide)

end Goldbach

#print axioms Goldbach.conjecture_iff_forall_upTo
#print axioms Goldbach.upTo_naive
#print axioms Goldbach.upTo_kernel
#print axioms Goldbach.upTo_native
