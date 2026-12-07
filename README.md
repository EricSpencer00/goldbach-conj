![runs/thru-1b.png](runs/thru-1b.png)

Goldbach's conjecture says every even number above 2 is the sum of two primes. No one has proved it. This script checks it for every even number from 4 to 1,000,000 and prints sample decompositions, so a counterexample would show up as a failure.

- **Every even number checked.** `goldbach_check.py` covers 4 through 1,000,000 with a prime sieve.
- **Sample decompositions.** Prints the first pairs of primes for each even number.
- **Large run saved.** `runs/` holds the output of a run up to 1 billion.
- **Fast.** The 1,000,000 check finishes in about 0.2 seconds.

## Run it

```sh
python3 goldbach_check.py
```

A simple proof of the Goldbach Conjecture for numbers 4 through 1 billion.

In my own words: The Goldbach Conjecture states that all even numbers after 2 can be created by adding only 2 prime numbers together.

```
Elapsed time: 0.224s
Sample decompositions (up to 10):
4 = 2 + 2
6 = 3 + 3
8 = 3 + 5
10 = 3 + 7
12 = 5 + 7
14 = 3 + 11
16 = 3 + 13
18 = 5 + 13
20 = 3 + 17
22 = 3 + 19
```
