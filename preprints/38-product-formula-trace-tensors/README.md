# [A Product Formula for the Approximation of Trace Tensors](paper.pdf)

David Leen · December 12, 2026 · Revised December 20, 2026 · Preprint 38 · [CC BY 4.0](../LICENSE)

[TeX](paper.tex) · [Metadata](zenodo.json) · [Exact checks](verify/verify_all.py)

## One rate, two optimizations

Take the multiplication table $T(x,y,z)=\operatorname{Tr}(xyz)$ on an order $A$ of rank $d$ and discriminant $D$. For the $n$th grouped tensor power, remove a sum of $o(d^n)$ slices. How small can the remaining array be made in Euclidean norm? How large a common integer divisor can be forced in it?

After dividing the norm by $d^{n/2}$ and taking $n$th roots, both optimal rates are $|D|^{3/(2d)}$. Theorem 1.1 constructs **one integral remainder** realizing both rates simultaneously. Even with an independent exponentially smaller real error and an exponentially bounded denominator, the divisor rate cannot increase. At any fixed prime the optimal valuation per copy is $3v_p(D)/(2d)$.

The theorem allows any number of arguments, two observing the whole algebra and the rest observing subalgebras with uniform fibres. It permits a multiplier and independent full lattices. Theorem 5.1 extends the result to every integral tensor equivalent to a full diagonal over the algebraic numbers.

## What the proof uses

Triangular matrices on typical words expose almost the same determinant power on all surviving entries. Two integral factorizations and a Bézout identity make this hold at all primes. For the converse, contracting partial observations by differences of short integer vectors preserves most labels. A nonzero minor must then obey both the real and arithmetic bounds.

In the order $\mathbb Z[\sqrt 2]$ the 256th power has entry gcd $2^{256}$. Removing fewer than $0.63\%$ of $2^{256}$ slices makes the remainder divisible by $2^{450}$. Section 5 gives a certificate by binomial counts.

## Application to integer paths

* Theorem 6.1 relates the same rate to the actual fields of the quadratic trees of [Paper 37](../37-arboreal-independence/). Two arguments see the full window. The third sees just the odd departures.
* At depth one, the limiting dyadic exponent is $15/4$ exactly for windows of length at least three starting on the unit cycle. On other cycles it stabilizes above this value for growing windows. It diverges on every nonrepeating positive path.
* Theorem 8.1 recovers lower and upper exponential growth from the real and dyadic costs even for **one copy**, in specified bases on growing windows. Corollary 9.1 recovers odd visit times by second differences from evaluation lattices.

**Corollary 6.3** applies [rational BSD rank equality](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/386.md) as an additional hypothesis. For at least 36 consecutive odd states of the run from $2^h-1$, the curve $y^2+y=x^3-x$ has rank at least $[K_U:\mathbb Q]/2$ over the depth-one field. The [field calculation](../../research/bsd-collatz/fields.md) uses the quadratic character at 37. The tensor estimates are independent of this hypothesis.

These are written proofs for review. No $abc$, Vojta or absolute shtuka hypothesis is used. The growing-depth application uses the written simultaneous specialization theorem of Paper 37. The path results classify the possible outcomes and do not force a return. Neither Lean verification nor priority is claimed.

## Reproduction

~~~sh
python3 -B verify/verify_all.py
tectonic -X compile paper.tex
~~~

The finite verifier uses the Python standard library. It checks the explicit multiplicity example, balanced projections, the limitation on the mixed-error claim, denominator patching, trace pairings, the three-state separation and Vandermonde minima.

## Citation

~~~bibtex
@misc{Leen2026TraceTensors,
  author = {Leen, David},
  title = {{A Product Formula for the Approximation of Trace Tensors}},
  howpublished = {Preprint 38, \url{https://github.com/dleen/math/blob/main/preprints/38-product-formula-trace-tensors/paper.pdf}},
  year = {2026}
}
~~~
