# Palindromic Prime Products

Let $p$ and $q$ be decimal palindromic primes that avoid the digit $1$, and suppose $pq$ is also a palindrome. Every digit of either factor belongs to $\{0,2,3,4\}$, and each factor is either $2$ or begins with $3$. These results answer Questions 2 and 3 of the original post. The finiteness question in Question 1 remains open. [Original question](https://math.stackexchange.com/questions/3198101) · [Left to Solve entry](https://lefttosolve.com/p/mse-3198101)

## Proof

### The width of the product

Every even-length decimal palindrome is divisible by $11$. Since $10\equiv-1\pmod{11}$, the two digits at mirrored positions cancel in the alternating digit sum. The primes $p$ and $q$ both avoid $1$, so neither is $11$. It follows that none of $p$, $q$, and $pq$ is divisible by $11$. All three palindromes therefore have odd length.

If $p$ and $q$ have $m$ and $n$ digits, their product has either $m+n-1$ or $m+n$ digits. The sum $m+n$ is even, so $pq$ has exactly $m+n-1$ digits. This is also the number of columns in the multiplication before any carries are made.

### The multiplication has no carries

Number the digits of $p$ and $q$ from the units place as $a_i$ and $b_j$. The sum in column $k$ before carrying is

$$
c_k = \sum_{i+j=k} a_i b_j.
$$

Put $L=m+n-2$. Since both factors are palindromes, the map $(i,j)\mapsto(m-1-i,n-1-j)$ shows that $c_k=c_{L-k}$. Write the actual digits of $pq$ as $d_0,\ldots,d_L$. These are symmetric too. The lists $c$ and $d$ give the same value when the entries are weighted by ascending powers of $10$, and symmetry makes their values equal under descending powers as well.

To see why this forces $c=d$, consider two equal-length lists of nonnegative integers $x_0,\ldots,x_L$ and $y_0,\ldots,y_L$ whose weighted values agree in both directions, with every $y_i<10$. When $x_0$ and $y_0$ are treated as the leading entries, $x_0>y_0$ would make the contribution of $x_0$ alone at least $(y_0+1)10^L$. That exceeds the entire value of $y$, so $0\le x_0\le y_0\le9$. Treating the same entries as units and reducing the other equality modulo $10$ gives $x_0\equiv y_0\pmod{10}$. Hence $x_0=y_0$. Canceling their contributions leaves two shorter lists whose weighted values still agree in both directions. Induction gives equality at every position.

Applying this to $c$ and $d$ proves that every column sum before carrying is less than $10$.

### Allowed digits and leading digits

The units digit $a_0$ equals the leading digit of $p$, which is positive and differs from $1$. Thus $a_0\ge2$. For every digit $b_j$ of $q$, the product $a_0b_j$ is one term of column sum $c_j$. Consequently $2b_j\le a_0b_j\le 9$, so $b_j\le4$. The exclusion of $1$ leaves exactly the allowed digits $0,2,3,4$. Interchanging $p$ and $q$ proves the claim for both factors.

A leading digit of $2$ or $4$ is also the units digit and gives an even prime, hence the prime $2$. In all other cases the leading digit is $3$, which means $3\cdot10^k\le q<4\cdot10^k$ for some $k\ge0$. The same conclusion applies to $p$.

### The converse and the finiteness question

For any palindromic prime $q$ over $\{0,2,3,4\}$, multiplying each digit by $2$ produces digits at most $8$ and preserves symmetry. Thus $2q$ is a palindrome. For example, $2\times30203=60406$.

Let $S$ be the set of palindromic primes over these four digits. Every admissible ordered pair lies in $S\times S$, and $q\mapsto(2,q)$ injects $S$ into the set of admissible pairs. The set of pairs is therefore finite exactly when $S$ is finite.

## Verify with Lean

With [Elan](https://github.com/leanprover/elan) installed, run this command from the repository root. The toolchain file pins Lean 4.22.0. The proof uses the Lean standard library.

```sh
lean -DwarningAsError=true PalPrime.lean
```

- `PalPrime.digit_bound` proves the digit restriction.
- `PalPrime.size_bound` proves the leading-digit restriction.
- `PalPrime.partner_iff` characterizes the primes that occur in at least one admissible pair.

Lean's axiom audit reports only `propext`, `Classical.choice`, and `Quot.sound` for those three theorems. [Lean source](PalPrime.lean)

## Attribution

This standard-library implementation and English exposition were prepared for `pq321` with assistance from OpenAI Codex.

- In 2019, kccu reported computational evidence for the digit restriction and observed that it implies the leading-digit restriction. Nickgard proposed the carry-free argument and said they had reached the conclusion without proof. [kccu's comment](https://math.stackexchange.com/questions/3198101#comment6608002_3198101) · [nickgard's comment](https://math.stackexchange.com/questions/3198101#comment6608990_3198101)
- In 2012, Proposition 14 of *On Polynomial Pairs of Integers* proved a related case by induction from both ends of the product. It treats an $n$-digit number $A$ multiplied by its digital reversal $A^*$ when $AA^*$ is a $(2n-1)$-digit palindrome. [Proposition 14](https://arxiv.org/html/1210.7593#Thmtheorem14)
- In November 2026, `kelanok` published an earlier Lean formalization covering both supplementary questions, the converse construction, and the equivalent finiteness question. [Earlier Lean submission](https://github.com/lefttosolve2/open-math-agents/pull/117875/files)
