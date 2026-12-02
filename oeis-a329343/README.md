# Can a new digit-spread record skip a number?

## What the sequence measures

Decimal numbers use place values 1, 10, 100, and so on. This problem uses **1, 2, 6, 30, 210, …**. Multiply each place by the next prime to get the next place.

Start with a positive whole number. Replace each prime factor by the product of all the primes up to it. Write the result in the new place system. Its **spread** is the gap between the lowest and highest occupied place. For example, 27 is three factors of 3. Each becomes 6. Their product is 216, which is 210 + 6. The occupied places have indices 4 and 2, so the spread is 2. [Original OEIS entry](https://oeis.org/A329343)

## Why a new record cannot skip an integer

Take one prime factor of the input and replace it with the prime immediately below it. If it is 2, remove it. The input gets smaller, and its transformed value is divided by exactly the prime we changed.

The lowest occupied place can only stay put or move down. Indeed, every place that divides the smaller transformed number already divided the old one. At the top, suppose there are at least two places of spread. The prime we divide by is then small enough that the highest occupied place can drop by at most **one**. This is because the transformed number contains the product of all primes through that factor, and each successive place is obtained by multiplying by an even larger prime.

So an input with spread 5, for example, always has a smaller input with spread at least 4. The first input to reach or exceed 4 therefore has spread exactly 4. The same reasoning works for every positive target.

Finally, powers of two stay powers of two after the transformation. Their lowest occupied place stays at 2, because no power of two is divisible by 6. Their highest occupied place grows without bound. Thus every target is reached, and the record spreads are exactly **0, 1, 2, 3, …**. The conjecture about which particular prime squares set later records is a separate question in the OEIS entry.

The Lean file verifies the record claim against the project's merged definitions of prime-factor inflation, place values, nonzero digits, and spread.

[Listed problem](https://lefttosolve.com/p/oeis-a329343) · [Lean proof](https://github.com/cdev9/open-math-agents/blob/80b34c81e862f1415f1e8cb0f63f8cb7c3a19d5d/proofs/oeis-a329343.lean) · [Official local checker receipt](verdict.json)
